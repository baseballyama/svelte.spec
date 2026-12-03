import { defineTest } from '#harness';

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

export default defineTest({
	spec: ["lib.motion.legacy.spring.promise"],
	description: "The promise of set resolves after the frame in which the store settles; a promise superseded by another set never settles (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const store = module.spring(0);
		const m = new LegacySpringModel(0);
		const p1 = store.set(1);
		m.set(1, 0);
		raf.tick(16);
		m.frame(16);
		const p2 = store.set(2);
		m.set(2, 16);
		let t = 16;
		while (true) {
			t += 16;
			m.frame(t);
			if (!m.running) break;
			raf.tick(t);
			assert.equal(await promiseState(p2), 'pending');
		}
		raf.tick(t);
		assert.equal(await promiseState(p2), 'fulfilled');
		assert.equal(await promiseState(p1), 'pending');
	},
});
