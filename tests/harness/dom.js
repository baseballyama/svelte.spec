/**
 * DOM environment for runtime tests: one jsdom window per worker process, exposed as globals,
 * a fake animation clock (`requestAnimationFrame`, `performance.now`) and a Web Animations
 * (`Element.prototype.animate`) polyfill driven by that clock.
 *
 * The Animation polyfill is adapted from svelte/packages/svelte/tests/animation-helpers.js
 * (https://github.com/sveltejs/svelte), Copyright (c) 2016-2025 Svelte Contributors, MIT License.
 * Unlike the original it uses no Svelte internals: it only overrides globals that a conforming
 * runtime reads lazily.
 */
import { JSDOM, VirtualConsole } from 'jsdom';

/** Globals that Node also defines but that must come from jsdom so they interoperate with its DOM (plus every `*Event` class). */
const FORCE_FROM_WINDOW = new Set([
	'Event',
	'EventTarget',
	'AbortController',
	'AbortSignal',
	'navigator',
	'FormData',
	'Blob',
	'File',
	'DOMException',
	'location'
]);

/** Globals that stay Node's own even though jsdom defines them. */
const KEEP_NODE = new Set([
	'console',
	'setTimeout',
	'clearTimeout',
	'setInterval',
	'clearInterval',
	'queueMicrotask',
	'structuredClone',
	'performance',
	'crypto',
	'fetch',
	'URL',
	'URLSearchParams',
	'TextEncoder',
	'TextDecoder',
	'atob',
	'btoa',
	'WebSocket',
	'Headers',
	'Request',
	'Response'
]);

/** @type {Set<Animation>} */
const animations = new Set();
/** Animations that were already finished when their `onfinish` handler was assigned. */
/** @type {Set<Animation>} */
const pending_finishes = new Set();

/**
 * Runs `onfinish` handlers of animations that finished before the handler was assigned.
 * In a browser these run asynchronously before the next frame; the harness runs them at the next
 * observation point: `flushSync()` (as passed to tests), `raf.tick()`, or a microtask.
 * @returns {boolean} whether any handler ran
 */
function drain_finishes() {
	if (pending_finishes.size === 0) return false;
	const list = [...pending_finishes];
	pending_finishes.clear();
	for (const animation of list) animation._fire_finish();
	return true;
}
/** @type {Map<number, FrameRequestCallback>} */
let frame_callbacks = new Map();
let next_frame_id = 1;

/** The fake clock and the function that flushes the runtime under test. */
export const raf = {
	time: 0,
	/** @type {(fn?: () => any) => any} */
	runtimeFlush: () => {},
	/**
	 * `flushSync` of the runtime under test, followed by pending animation `onfinish` handlers
	 * (repeated until nothing is pending). This is the `flushSync` passed to tests.
	 * @param {() => any} [fn]
	 */
	flush(fn) {
		const result = raf.runtimeFlush(fn);
		let guard = 0;
		while (drain_finishes() && guard++ < 1000) raf.runtimeFlush();
		return result;
	},
	/**
	 * Advances the clock to `ms` (absolute), flushes pending updates, advances Web Animations and
	 * runs queued animation frame callbacks.
	 * @param {number} ms
	 */
	tick(ms) {
		raf.time = ms;
		raf.flush();
		for (const animation of animations) {
			animation._update();
		}
		const callbacks = frame_callbacks;
		frame_callbacks = new Map();
		for (const callback of callbacks.values()) {
			callback(raf.time);
		}
		raf.flush();
	},
	reset() {
		// Let animation loops left by the previous test run to completion. The runtime only
		// requests a frame when its task set becomes non-empty, so dropping a pending callback
		// would stop its loop for every later test in this worker.
		for (let i = 0; i < 100 && (frame_callbacks.size > 0 || animations.size > 0); i++) {
			try {
				raf.tick(raf.time + 10_000);
			} catch {
				// errors from a previous test's leftovers are not attributed to the next test
			}
		}
		raf.time = 0;
		animations.clear();
		pending_finishes.clear();
		frame_callbacks = new Map();
	}
};

/** @type {JSDOM | null} */
let dom = null;

/**
 * @param {{ onError: (error: unknown) => void, onJsdomError?: (error: unknown) => void }} handlers
 */
export function setupDom({ onError, onJsdomError }) {
	if (dom) return dom.window;

	const virtualConsole = new VirtualConsole();
	virtualConsole.on('jsdomError', (e) => onJsdomError?.(e));

	dom = new JSDOM('<!doctype html><html><head></head><body><main></main></body></html>', {
		url: 'http://localhost/',
		virtualConsole
	});
	const window = /** @type {any} */ (dom.window);

	for (const key of Object.getOwnPropertyNames(window)) {
		if (KEEP_NODE.has(key)) continue;
		if (key in globalThis && !FORCE_FROM_WINDOW.has(key) && !/Event$/.test(key)) continue;
		try {
			Object.defineProperty(globalThis, key, {
				configurable: true,
				writable: true,
				value: window[key]
			});
		} catch {
			// some properties are not transferable; ignore
		}
	}

	Object.defineProperty(globalThis, 'window', { configurable: true, writable: true, value: window });
	Object.defineProperty(globalThis, 'document', {
		configurable: true,
		writable: true,
		value: window.document
	});

	/** @param {FrameRequestCallback} callback */
	const requestAnimationFrame = (callback) => {
		const id = next_frame_id++;
		frame_callbacks.set(id, callback);
		return id;
	};
	/** @param {number} id */
	const cancelAnimationFrame = (id) => {
		frame_callbacks.delete(id);
	};
	for (const target of [globalThis, window]) {
		target.requestAnimationFrame = requestAnimationFrame;
		target.cancelAnimationFrame = cancelAnimationFrame;
	}

	const real_performance = globalThis.performance;
	const fake_performance = Object.create(real_performance, {
		now: { value: () => raf.time, configurable: true }
	});
	Object.defineProperty(globalThis, 'performance', {
		configurable: true,
		writable: true,
		value: fake_performance
	});
	Object.defineProperty(window, 'performance', {
		configurable: true,
		writable: true,
		value: fake_performance
	});

	window.Element.prototype.animate = function (
		/** @type {any} */ keyframes,
		/** @type {any} */ options
	) {
		const animation = new Animation(this, keyframes, options);
		animations.add(animation);
		animation._update();
		return animation;
	};
	window.Element.prototype.getAnimations = function () {
		return Array.from(animations).filter((a) => a.target === this);
	};

	window.addEventListener(
		'error',
		(/** @type {ErrorEvent} */ e) => {
			onError(e.error ?? new Error(e.message));
			e.preventDefault();
		},
		true
	);

	return window;
}

/**
 * Resets the document for a new test.
 * @param {string} styles CSS injected into the head
 */
export function resetDocument(styles) {
	const document = /** @type {Document} */ (globalThis.document);
	document.title = '';
	document.head.innerHTML = styles ? `<style>${styles}</style>` : '';
	document.body.innerHTML = '<main></main>';
	document.documentElement.removeAttribute('lang');
	document.documentElement.removeAttribute('dir');
	for (const attr of [...document.body.attributes]) document.body.removeAttribute(attr.name);
	raf.reset();
	return /** @type {HTMLElement} */ (document.querySelector('main'));
}

class Animation {
	/** @type {any[]} */
	#keyframes;
	#duration;
	#delay;
	#fill;
	#offset = raf.time;
	/** @type {Set<string>} */
	#applied_props = new Set();
	#onfinish = () => {};
	#oncancel = () => {};

	/** @type {any} */
	target;
	/** @type {number | null} */
	currentTime = 0;
	/** @type {number | null} */
	startTime = 0;
	playState = 'running';

	/**
	 * @param {Element} target
	 * @param {any} keyframes
	 * @param {any} options
	 */
	constructor(target, keyframes, options) {
		this.target = target;
		this.#keyframes = Array.isArray(keyframes) ? keyframes : [];
		if (typeof options === 'number') {
			this.#duration = options;
			this.#delay = 0;
			this.#fill = 'none';
		} else {
			const { duration = 0, delay = 0, fill = 'none' } = options ?? {};
			this.#duration = typeof duration === 'object' ? 0 : Math.round(+duration);
			this.#delay = delay;
			this.#fill = fill;
		}
	}

	_update() {
		if (this.playState !== 'running') return;

		this.currentTime = raf.time - this.#offset - this.#delay;
		if (this.currentTime < 0) return;

		const target_frame = this.#duration === 0 ? 1 : this.currentTime / this.#duration;
		this.#apply_keyframe(target_frame);

		if (this.currentTime >= this.#duration) {
			this.currentTime = this.#duration;
			this.playState = 'finished';

			if (this.#fill !== 'forwards' && this.#fill !== 'both') {
				this.#clear_styles();
				animations.delete(this);
			}

			this.#onfinish();
		}
	}

	/** @param {number} t */
	#apply_keyframe(t) {
		if (this.#keyframes.length === 0) return;

		const n = Math.min(1, Math.max(0, t)) * (this.#keyframes.length - 1);
		const lower = this.#keyframes[Math.floor(n)];
		const upper = this.#keyframes[Math.ceil(n)];

		let frame = lower;
		if (lower !== upper) {
			frame = {};
			for (const key in lower) {
				frame[key] = interpolate(lower[key], upper[key], n % 1);
			}
		}

		for (const prop in frame) {
			if (prop === 'offset' || prop === 'easing' || prop === 'composite') continue;
			this.#applied_props.add(prop);
			this.target.style[prop] = frame[prop];
		}
	}

	#clear_styles() {
		for (const prop of this.#applied_props) {
			this.target.style[prop] = null;
		}
		this.#applied_props.clear();
	}

	cancel() {
		this.#clear_styles();
		this.currentTime = null;
		this.startTime = null;
		this.playState = 'idle';
		this.#oncancel();
		animations.delete(this);
	}

	finish() {
		if (this.playState === 'finished' || this.playState === 'idle') return;
		this.#apply_keyframe(1);
		this.currentTime = this.#duration;
		this.playState = 'finished';
		if (this.#fill !== 'forwards' && this.#fill !== 'both') {
			this.#clear_styles();
			animations.delete(this);
		}
		this.#onfinish();
	}

	pause() {
		if (this.playState === 'running') this.playState = 'paused';
	}

	play() {
		if (this.playState === 'paused') this.playState = 'running';
	}

	/** @param {() => void} fn */
	set onfinish(fn) {
		this.#onfinish = () => {
			fn();
			this.#onfinish = () => {};
		};

		if (this.playState === 'finished') {
			pending_finishes.add(this);
			queueMicrotask(drain_finishes);
		}
	}

	_fire_finish() {
		if (this.playState === 'finished') this.#onfinish();
	}

	/** @param {() => void} fn */
	set oncancel(fn) {
		this.#oncancel = () => {
			fn();
			this.#oncancel = () => {};
		};
	}

	addEventListener() {}
	removeEventListener() {}
}

/**
 * @param {string} a
 * @param {string} b
 * @param {number} p
 */
function interpolate(a, b, p) {
	a = String(a);
	b = String(b);
	if (a === b) return a;

	const fallback = p < 0.5 ? a : b;
	const a_match = a.match(/[\d.]+|[^\d.]+/g);
	const b_match = b.match(/[\d.]+|[^\d.]+/g);

	if (!a_match || !b_match) return fallback;
	if (a_match.length !== b_match.length) return fallback;

	let result = '';
	for (let i = 0; i < a_match.length; i += 2) {
		const a_num = parseFloat(a_match[i]);
		const b_num = parseFloat(b_match[i]);
		result += a_num + (b_num - a_num) * p;
		if (a_match[i + 1] !== b_match[i + 1]) return fallback;
		result += a_match[i + 1] ?? '';
	}
	return result;
}
