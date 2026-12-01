import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	if (Number.isNaN(expected)) return assert.ok(Number.isNaN(actual), message + ': expected NaN, got ' + actual);
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}
/** Parses CSS text into [property, value] pairs, normalizing insignificant white space. */
function decls(css) {
	return css
		.split(';')
		.map((s) => s.trim())
		.filter(Boolean)
		.map((s) => {
			const i = s.indexOf(':');
			const value = s
				.slice(i + 1)
				.trim()
				.replace(/\s+/g, ' ')
				.replace(/\s*,\s*/g, ', ')
				.replace(/\(\s+/g, '(')
				.replace(/\s+\)/g, ')');
			return [s.slice(0, i).trim(), value];
		});
}

/** Deep comparison with tolerance (numbers), time values (Dates), arrays and plain objects. */
function closeDeep(assert, actual, expected, message = '') {
	if (typeof expected === 'number') return close(assert, actual, expected, message);
	if (expected instanceof Date) {
		assert.ok(actual instanceof Date, message + ': expected a Date');
		return close(assert, actual.getTime(), expected.getTime(), message + ' (time value)');
	}
	if (Array.isArray(expected)) {
		assert.ok(Array.isArray(actual), message + ': expected an Array');
		assert.equal(actual.length, expected.length, message + ': length');
		expected.forEach((e, i) => closeDeep(assert, actual[i], e, message + '[' + i + ']'));
		return;
	}
	if (expected !== null && typeof expected === 'object') {
		assert.deepEqual(Object.keys(actual), Object.keys(expected), message + ': keys');
		for (const k of Object.keys(expected)) closeDeep(assert, actual[k], expected[k], message + '.' + k);
		return;
	}
	assert.equal(actual, expected, message);
}

/** Settles after a macrotask: 'pending', 'fulfilled' or 'rejected'. */
async function promiseState(p) {
	let state = 'pending';
	p.then(
		() => (state = 'fulfilled'),
		() => (state = 'rejected')
	);
	await new Promise((r) => setTimeout(r, 0));
	return state;
}

/** SpringStep of the specification. */
function springStep(ctx, last, current, target) {
	if (typeof current === 'number' || Object.prototype.toString.call(current) === '[object Date]') {
		const delta = target - current;
		const velocity = (current - last) / (ctx.dt || 1 / 60);
		const spring = ctx.stiffness * delta;
		const damper = ctx.damping * velocity;
		const acceleration = (spring - damper) * ctx.invMass;
		const d = (velocity + acceleration) * ctx.dt;
		if (Math.abs(d) < ctx.precision && Math.abs(delta) < ctx.precision) return target;
		ctx.settled = false;
		return current instanceof Date ? new Date(current.getTime() + d) : current + d;
	}
	if (Array.isArray(current)) return current.map((_, i) => springStep(ctx, last[i], current[i], target[i]));
	if (typeof current === 'object') {
		const next = {};
		for (const k in current) next[k] = springStep(ctx, last[k], current[k], target[k]);
		return next;
	}
	throw new Error('cannot spring');
}

/** The Spring class of the specification, driven by explicit times. */
class SpringModel {
	constructor(value, options = {}) {
		this.current = value;
		this.target = value;
		this.stiffness = typeof options.stiffness === 'number' ? Math.max(0, Math.min(1, options.stiffness)) : 0.15;
		this.damping = typeof options.damping === 'number' ? Math.max(0, Math.min(1, options.damping)) : 0.8;
		this.precision = typeof options.precision === 'number' ? options.precision : 0.01;
		this.last = undefined;
		this.lastTime = 0;
		this.invMass = 1;
		this.momentum = 0;
		this.running = false;
		this.rate = 0;
	}
	set(value, now, options) {
		if (options?.instant || this.current === undefined) {
			this.running = false;
			this.target = this.current = this.last = value;
			return;
		}
		if (options?.preserveMomentum) {
			this.invMass = 0;
			this.momentum = options.preserveMomentum;
		}
		this.target = value;
		this.last ??= this.current;
		if (!this.running) {
			this.lastTime = now;
			this.rate = 1000 / (this.momentum * 60);
			this.running = true;
		}
	}
	frame(now) {
		if (!this.running) return;
		this.invMass = Math.min(this.invMass + this.rate, 1);
		const elapsed = Math.min(now - this.lastTime, 1000 / 30);
		const ctx = {
			invMass: this.invMass,
			stiffness: this.stiffness,
			damping: this.damping,
			precision: this.precision,
			settled: true,
			dt: (elapsed * 60) / 1000
		};
		const next = springStep(ctx, this.last, this.current, this.target);
		this.last = this.current;
		this.lastTime = now;
		this.current = next;
		if (ctx.settled) this.running = false;
	}
}

/** The spring store of the specification, driven by explicit times. */
class LegacySpringModel {
	constructor(value, opts = {}) {
		this.value = value;
		this.target = value;
		this.last = value;
		this.stiffness = opts.stiffness ?? 0.15;
		this.damping = opts.damping ?? 0.8;
		this.precision = opts.precision ?? 0.01;
		this.invMass = 1;
		this.recovery = 0;
		this.running = false;
		this.cancel = false;
	}
	set(value, now, opts = {}) {
		this.target = value;
		if (this.value == null || opts.hard || (this.stiffness >= 1 && this.damping >= 1)) {
			this.cancel = true;
			this.lastTime = now;
			this.last = value;
			this.value = value;
			return;
		} else if (opts.soft) {
			const rate = opts.soft === true ? 0.5 : +opts.soft;
			this.recovery = 1 / (rate * 60);
			this.invMass = 0;
		}
		if (!this.running) {
			this.lastTime = now;
			this.cancel = false;
			this.running = true;
		}
	}
	frame(now) {
		if (!this.running) return;
		if (this.cancel) {
			this.cancel = false;
			this.running = false;
			return;
		}
		this.invMass = Math.min(this.invMass + this.recovery, 1);
		const elapsed = Math.min(now - this.lastTime, 1000 / 30);
		const ctx = {
			invMass: this.invMass,
			stiffness: this.stiffness,
			damping: this.damping,
			precision: this.precision,
			settled: true,
			dt: (elapsed * 60) / 1000
		};
		const next = springStep(ctx, this.last, this.value, this.target);
		this.lastTime = now;
		this.last = this.value;
		this.value = next;
		if (ctx.settled) this.running = false;
	}
}

/** Advances the clock frame by frame (every 16 ms from `from`) while `more()` is true; returns the last time. */
function runFrames(raf, from, each, more, limit = 2000) {
	let t = from;
	for (let i = 0; more(); i++) {
		if (i > limit) throw new Error('did not settle');
		t += 16;
		raf.tick(t);
		each(t, i);
	}
	return t;
}

export default defineTest({
	spec: ["lib.motion.spring.set-options","lib.motion.legacy.spring.set-options"],
	description: "Spring.prototype.set ignores hard and soft, accepts null options, and has no stiffness/damping shortcut; the spring store ignores instant and preserveMomentum (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const get = (store) => {
			let v;
			store.subscribe((x) => (v = x))();
			return v;
		};
		const a = new module.Spring(0);
		a.set(5, { hard: true });
		assert.equal(a.target, 5);
		assert.equal(a.current, 0);
		const b = new module.Spring(0);
		b.set(5, { soft: true });
		assert.equal(b.current, 0);
		const c = new module.Spring(0);
		c.set(5, null);
		assert.equal(c.target, 5);
		assert.equal(c.current, 0);
		const d = new module.Spring(0, { stiffness: 1, damping: 1 });
		d.set(5);
		assert.equal(d.current, 0);
		const e = module.spring(0);
		e.set(5, { instant: true });
		assert.equal(get(e), 0);
		const f = module.spring(0);
		f.set(5, { preserveMomentum: 1000 });
		assert.equal(get(f), 0);
		// all of them move in the next frame
		raf.tick(16);
		for (const [name, v] of [['hard', a.current], ['soft', b.current], ['null', c.current], ['stiff', d.current], ['instant', get(e)], ['momentum', get(f)]]) {
			assert.ok(v > 0, name + ' moved: ' + v);
		}
		for (const s of [a, b, c, d]) s.set(5, { instant: true });
		e.set(5, { hard: true });
		f.set(5, { hard: true });
		// the cancelled store movements end in the next frame
		raf.tick(32);
	},
});
