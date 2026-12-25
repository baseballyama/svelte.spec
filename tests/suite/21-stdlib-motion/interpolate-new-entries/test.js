import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.interpolate.array', 'lib.motion.interpolate.object', 'lib.motion.interpolate.new-entries'],
	description: 'Array elements and object properties that only the target has take the target value from the first frame, while the others are interpolated (client only: frame tasks run in animation frames)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],
	async test({ module, assert, raf }) {
		const array = new module.Tween([40, 80], { duration: 100, easing: (t) => t });
		const object = new module.Tween({ x: 0 }, { duration: 100, easing: (t) => t });
		const done = Promise.all([array.set([60, 80, 10]), object.set({ x: 10, y: 20 })]);

		raf.tick(50);
		assert.deepEqual(array.current, [50, 80, 10]);
		assert.deepEqual(object.current, { x: 5, y: 20 });

		raf.tick(101);
		await done;
		assert.deepEqual(array.current, [60, 80, 10]);
		assert.deepEqual(object.current, { x: 10, y: 20 });
	}
});
