import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.spring.shape', 'lib.motion.spring.invalid-type'],
	description:
		'A component of the current value of a Spring that the target does not have is dropped without an error, also when it could not be animated (expected failure: the reference throws in the first frame; client only: animation frames)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],

	test({ module, assert, raf }) {
		const array = new module.Spring([1, 'a']);
		const object = new module.Spring({ x: 1, name: 'a' });
		array.set([2]);
		object.set({ x: 2 });
		raf.tick(16);
		assert.equal(array.current.length, 1);
		assert.ok(array.current[0] > 1 && array.current[0] < 2);
		assert.deepEqual(Object.keys(object.current), ['x']);
	}
});
