import { defineTest } from '#harness';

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
