import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.tween.interpolate-option"],
	description: "interpolate is called with current and the target when the movement starts; its result is called with the eased fraction in each frame (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const calls = [];
		const fractions = [];
		const tw = new module.Tween('a', {
			duration: 100,
			easing: (x) => x * x,
			interpolate: (a, b) => {
				calls.push([a, b]);
				return (t) => (fractions.push(t), a + b + t);
			}
		});
		tw.set('b');
		assert.deepEqual(calls, []);
		raf.tick(50);
		assert.deepEqual(calls, [['a', 'b']]);
		assert.deepEqual(fractions, [0.25]);
		assert.equal(tw.current, 'ab0.25');
		raf.tick(100);
		assert.deepEqual(fractions, [0.25, 1]);
		raf.tick(101);
		assert.equal(tw.current, 'b');
		assert.equal(calls.length, 1);
	},
});
