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

export default defineTest({
	spec: ["lib.motion.legacy.spring.immediate"],
	description: "set is immediate (synchronous, resolved promise) for an undefined or null value, with hard: true, or when stiffness and damping are both at least 1, including values above 1 (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const get = (store) => {
			let v;
			store.subscribe((x) => (v = x))();
			return v;
		};
		const a = module.spring();
		let p = a.set(5);
		assert.equal(get(a), 5);
		assert.equal(await promiseState(p), 'fulfilled');
		const b = module.spring(null);
		b.set(6);
		assert.equal(get(b), 6);
		const c = module.spring(0);
		c.set(100);
		raf.tick(16);
		assert.ok(get(c) > 0 && get(c) < 100);
		p = c.set(7, { hard: true });
		assert.equal(get(c), 7);
		assert.equal(await promiseState(p), 'fulfilled');
		// the running movement is cancelled
		raf.tick(32);
		raf.tick(48);
		assert.equal(get(c), 7);
		const d = module.spring(0, { stiffness: 1, damping: 1 });
		d.set(8);
		assert.equal(get(d), 8);
		// values above 1 are not clamped and also make set immediate
		const d2 = module.spring(0, { stiffness: 2, damping: 1.5 });
		p = d2.set(8);
		assert.equal(get(d2), 8);
		assert.equal(await promiseState(p), 'fulfilled');
		const d3 = module.spring(0);
		d3.stiffness = 1.5;
		d3.damping = 3;
		d3.set(4);
		assert.equal(get(d3), 4);
		const e = module.spring(0);
		e.stiffness = 1;
		e.damping = 0.99;
		e.set(9);
		assert.equal(get(e), 0);
		e.set(9, { hard: true });
		raf.tick(64);
		raf.tick(80);
		assert.equal(get(e), 9);
	},
});
