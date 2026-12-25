import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.lazy'],
	description: 'A derived that is assigned before it is read is evaluated by the assignment, not when it is created nor when it is read afterwards (client: the reactivity model is not used on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, logs }) {
		assert.deepEqual(logs.splice(0), []);
		module.setD(5);
		assert.deepEqual(logs.splice(0), ['evaluate 1']);
		assert.equal(module.getD(), 5);
		assert.deepEqual(logs.splice(0), []);
		module.setA(2);
		assert.equal(module.getD(), 2);
		assert.deepEqual(logs.splice(0), ['evaluate 2']);
	}
});
