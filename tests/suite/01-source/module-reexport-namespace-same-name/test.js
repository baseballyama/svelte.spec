import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.module.evaluation'],
	description: 'The exported name of export * as s from is no reference to a state variable s of the module: the module has the export',
	kind: 'runtime',
	test({ module, assert }) {
		assert.equal(module.s.x, 3);
		assert.equal(module.value, 2);
	},

	testServer({ module, assert }) {
		assert.equal(module.s.x, 3);
		assert.equal(module.value, 2);
	}
});
