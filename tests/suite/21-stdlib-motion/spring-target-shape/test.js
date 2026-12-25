import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.spring.shape', 'lib.motion.spring.settle'],
	description:
		'Array elements and object properties that only the target of a Spring has get their target value in the first frame, and those that it does not have are dropped (expected failure: the reference keeps the shape of the current value; client only: animation frames)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],

	test({ module, assert, raf }) {
		const grow = new module.Spring([1]);
		const shrink = new module.Spring([1, 5]);
		const object = new module.Spring({ x: 0, old: 1 });
		grow.set([10, 2]);
		shrink.set([10]);
		object.set({ x: 10, y: 3 });

		raf.tick(16);
		assert.equal(grow.current.length, 2);
		assert.ok(grow.current[0] > 1 && grow.current[0] < 10);
		assert.equal(grow.current[1], 2);
		assert.equal(shrink.current.length, 1);
		assert.deepEqual(Object.keys(object.current), ['x', 'y']);
		assert.equal(object.current.y, 3);

		for (let t = 32; t < 10000; t += 16) raf.tick(t);
		assert.deepEqual(grow.current, [10, 2]);
		assert.deepEqual(shrink.current, [10]);
		assert.deepEqual(object.current, { x: 10, y: 3 });
	}
});
