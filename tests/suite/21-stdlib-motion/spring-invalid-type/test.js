import { defineTest } from '#harness';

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
	spec: ["lib.motion.spring.invalid-type"],
	description: "Springing a value that is not a Number, Date, Array or object (a string, a boolean, a function) throws an Error from the frame (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const s = new module.Spring('a');
		s.set('b');
		assert.equal(s.current, 'a');
		assert.throws(() => raf.tick(16), Error);
		s.set('c', { instant: true });
		const o = new module.Spring({ x: 1, y: true });
		o.set({ x: 2, y: false });
		assert.throws(() => raf.tick(32), Error);
		o.set({ x: 2, y: false }, { instant: true });
		// a function is not springable, even with numeric properties
		const f = () => {};
		f.x = 1;
		const g = () => {};
		g.x = 5;
		const fs = new module.Spring(f);
		fs.set(g);
		assert.throws(() => raf.tick(48), Error);
		fs.set(g, { instant: true });
		// after aborting the throwing tasks, frame tasks run again
		const n = new module.Spring(0);
		n.set(1);
		runFrames(raf, 48, () => {}, () => n.current !== 1);
	},
});
