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
	spec: ["lib.motion.spring.settle"],
	description: "When the movement and the distance are below precision, the animation stops and current becomes the target (itself for a Number or Date, a new value with the target components for an Array or object) (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const from = new Date(0);
		const to = new Date(50);
		// time values of Dates are integers, so a Date spring settles only with a precision above the
		// largest step that truncates to 0 (see the NOTE in the Spring clause)
		const s = new module.Spring(from, { precision: 10 });
		s.set(to);
		let settledAt = 0;
		runFrames(
			raf,
			0,
			(t) => {
				if (s.current === to && !settledAt) settledAt = t;
			},
			() => s.current !== to
		);
		assert.equal(s.current, to);
		// no further frames change the value
		raf.tick(settledAt + 16);
		raf.tick(settledAt + 32);
		assert.equal(s.current, to);
		// a number target that is reached exactly
		const n = new module.Spring(0, { precision: 0.5 });
		n.set(1);
		const m = new SpringModel(0, { precision: 0.5 });
		m.set(1, settledAt + 32);
		const t1 = runFrames(raf, settledAt + 32, (t) => (m.frame(t), close(assert, n.current, m.current)), () => m.running);
		assert.equal(n.current, 1);
		// an Array or object target settles to a new value with the target components, not the target itself
		const arr = [1];
		const obj = { x: 1 };
		const a = new module.Spring([0], { precision: 0.5 });
		const o = new module.Spring({ x: 0 }, { precision: 0.5 });
		const pa = a.set(arr);
		const po = o.set(obj);
		let done = 0;
		pa.then(() => done++);
		po.then(() => done++);
		runFrames(raf, t1, () => {}, () => a.current[0] !== 1 || o.current.x !== 1);
		raf.tick(raf.time + 16);
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(done, 2, 'both springs settled');
		assert.deepEqual(a.current, [1]);
		assert.notEqual(a.current, arr);
		assert.deepEqual(o.current, { x: 1 });
		assert.notEqual(o.current, obj);
	},
});
