import { defineTest } from '#harness';

/** Starts a 100 ms linear tween from a to b at the current time and returns current halfway and at the end. */
function midway(module, raf, a, b, extra = () => {}) {
	const tw = new module.Tween(a, { duration: 100 });
	const t0 = raf.time;
	tw.set(b);
	raf.tick(t0 + 50);
	const mid = tw.current;
	extra(tw, t0);
	raf.tick(t0 + 101);
	return [mid, tw.current, tw];
}

export default defineTest({
	spec: ["lib.motion.interpolate.object"],
	description: "Objects are interpolated over the own enumerable keys of the second object, producing a new object for each t (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const seen = [];
		const [mid] = midway(module, raf, { x: 0, y: 1 }, { x: 10 }, (tw, t0) => {
			seen.push(tw.current);
			raf.tick(t0 + 60);
			seen.push(tw.current);
		});
		assert.deepEqual(mid, { x: 5 });
		assert.notEqual(seen[0], seen[1]);
		const proto = { inherited: 100 };
		const b = Object.create(proto);
		b.own = 2;
		const [mid2] = midway(module, raf, { own: 0, inherited: 0 }, b);
		assert.deepEqual(Object.keys(mid2), ['own']);
		assert.equal(mid2.own, 1);
		const [nested] = midway(module, raf, { p: { q: 0 }, s: 'a' }, { p: { q: 10 }, s: 'b' });
		assert.deepEqual(nested, { p: { q: 5 }, s: 'b' });
	},
});
