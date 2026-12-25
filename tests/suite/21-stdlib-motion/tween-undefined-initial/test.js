import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.tween.nullish-current', 'lib.motion.tween.duration-zero'],
	description:
		'A Tween whose current value is undefined or null is set at once, but an interpolate option is called with that value (expected failure: the first frame of the reference throws; client only: animation frames)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],

	async test({ module, assert, raf }) {
		for (const initial of [undefined, null]) {
			const tween = new module.Tween(initial);
			const done = tween.set(10);
			assert.equal(tween.current, 10);
			assert.equal(tween.target, 10);
			await done;
			raf.tick(16);
			assert.equal(tween.current, 10);
		}

		const calls = [];
		const custom = new module.Tween(undefined, {
			duration: 100,
			interpolate: (a, b) => {
				calls.push([a, b]);
				return (t) => (t < 1 ? 'moving' : b);
			}
		});
		custom.set(10);
		assert.equal(custom.current, undefined);
		raf.tick(32);
		assert.equal(custom.current, 'moving');
		assert.deepEqual(calls, [[undefined, 10]]);
	}
});
