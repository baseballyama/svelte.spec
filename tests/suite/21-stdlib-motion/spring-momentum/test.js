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
	spec: ["lib.motion.spring.momentum"],
	description: "preserveMomentum m sets the inverse mass to 0, which then recovers by 1000 / (m * 60) per frame (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		// a spring moving with some velocity
		const s = new module.Spring(0);
		const m = new SpringModel(0);
		s.set(100);
		m.set(100, 0);
		raf.tick(16);
		m.frame(16);
		raf.tick(32);
		m.frame(32);
		// stop it instantly, then start again with preserveMomentum
		s.set(0, { instant: true });
		m.set(0, 32, { instant: true });
		// let the frame scheduled before the instant set pass, so that the next frame task starts in a fresh frame
		raf.tick(48);
		s.set(100, { preserveMomentum: 200 });
		m.set(100, 48, { preserveMomentum: 200 });
		assert.equal(m.rate, 1000 / (200 * 60));
		let i = 0;
		runFrames(raf, 48, (t) => (m.frame(t), close(assert, s.current, m.current, 'frame ' + i++)), () => m.running);
		assert.equal(s.current, 100);
		// with an inverse mass of 0 the first frame does not accelerate: compare with a spring without momentum
		const a = new module.Spring(0);
		const b = new module.Spring(0);
		a.set(100, { preserveMomentum: 1000 });
		b.set(100);
		const t0 = raf.time;
		raf.tick(t0 + 16);
		assert.ok(a.current < b.current, 'the heavy spring moves less in its first frame');
		a.set(0, { instant: true });
		b.set(0, { instant: true });
	},
});
