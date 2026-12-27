/** The configurations of the transition directives. @param {any} _ @param {{ delay: number, duration: number }} options */
export const play = (_, options) => options;

/** The animation functions. @type {any[]} */
const functions = [{"dur":64,"css":true,"tick":true},{"dur":64,"css":true,"tick":true,"delay":32},{"dur":64,"tick":true,"square":true},{"delay":16,"css":true,"tick":true},{"css":true,"tick":true},{"dur":32,"css":true},{"delay":16,"dur":64,"tick":true},{"dur":64,"css":true,"tick":true,"delay":32,"deferred":true},{"css":true,"tick":true,"deferred":true}];

const out_of_flow = (/** @type {any} */ el) => ['absolute', 'fixed'].includes(el.style.position);
const key_of = (/** @type {any} */ el) => Number(el.dataset.key);

/** How far a removed item moves to the right and down when it is taken out of the flow. @type {Record<number, [number, number]>} */
const drop = {};

export class State {
	keys = $state.raw([1,2]);
	env = $state.raw([0, 0]);

	/** The keys that the last flush has set. */
	target = this.keys;
	/** What an effect of the flush writes to `env`. @type {number[] | undefined} */
	late;
	/** @type {string[]} */
	calls = [];
	/** @type {string[]} */
	events = [];
	/** The animations of user code. @type {Map<number, any>} */
	user = new Map();

	/** @param {{ keys: number[], env: number[], late?: number[] }} values */
	write({ keys, env, late }) {
		this.target = keys;
		this.keys = keys;
		this.env = env;
		this.late = late;
	}

	effect() {
		this.keys;
		if (this.late) this.env = this.late;
		this.late = undefined;
	}

	event = (/** @type {any} */ e) => {
		this.events.push(`${key_of(e.target)} ${e.type}`);
	};

	/** The parameters. @param {number} key */
	par(key) {
		return 10 * this.env[1] + key;
	}

	/** The animation function. @returns {any} */
	get fn() {
		const n = this.env[0];
		return (/** @type {any} */ node, /** @type {any} */ { from, to }, /** @type {any} */ p) => {
			const text = (/** @type {any} */ r) => [r.left, r.right, r.top, r.bottom].join(',');
			const items = [...node.parentNode.children].filter((el) => !el.inert).map(key_of);
			node.progress = undefined;
			this.calls.push(`${key_of(node)}: f${n} ${p} ${text(from)} -> ${text(to)} in [${items.join(', ')}]`);
			const { delay, dur, css, tick, square, deferred } = functions[n];
			const config = {
				...(delay === undefined ? {} : { delay }),
				...(dur === undefined ? {} : { duration: dur * ((p ?? 0) % 2 === 1 ? 2 : 1) * (to.top < from.top ? 4 : 1) }),
				...(square ? { easing: (/** @type {number} */ t) => t * t } : {}),
				...(css ? { css: (/** @type {number} */ t, /** @type {number} */ u) => `margin-left: 1px; opacity: ${u === 1 - t ? t : 7}` } : {}),
				...(tick ? { tick: (/** @type {number} */ t, /** @type {number} */ u) => (node.progress = u === 1 - t ? t * 65536 : -7) } : {})
			};
			// a deferred configuration, which is called with the direction of an intro
			return deferred ? (/** @type {any} */ { direction }) => (direction === 'in' ? config : {}) : config;
		};
	}

	/** The number of items in the flow. @param {any} el @param {(el: any) => boolean} shown */
	count = (el, shown) => [...el.parentNode.children].filter((x) => shown(x) && !out_of_flow(x)).length;

	/** getBoundingClientRect() @param {any} el */
	rect(el) {
		// the styles of the animation move the element
		let left = el.style.marginLeft === '1px' ? 100 : 0;
		let top = 0;
		let width = 100;
		let height = 10;
		const shown = (/** @type {any} */ x) => !x.inert;
		if (this.target.includes(key_of(el))) {
			for (const x of el.parentNode.children) {
				if (x === el) break;
				if (shown(x) && !out_of_flow(x)) top += 10;
			}
		} else {
			// an item that is being removed
			const [x, y] = (el.style.position === 'absolute' && drop[key_of(el)]) || [0, 0];
			left += x;
			top = 300 + this.count(el, (el) => this.target.includes(key_of(el))) + y;
		}
		return { left, top, width, height, right: left + width, bottom: top + height, x: left, y: top };
	}

	/** getComputedStyle() @param {any} el */
	computed(el) {
		const key = key_of(el);
		const count = this.count(el, (x) => this.target.includes(key_of(x)));
		return {
			position: el.style.position || 'static',
			width: el.style.width || `${30 + key + 100 * count}px`,
			height: el.style.height || `${10 + key}px`
		};
	}

	/** Starts or cancels an animation of user code. @param {number} key @param {any} el @param {boolean} on */
	animate(key, el, on) {
		if (on) this.user.set(key, el.animate([], { duration: 1e6 }));
		else this.user.get(key).cancel();
	}
}
