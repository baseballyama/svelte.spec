import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.nullish', 'use.server'],
	description: 'When the action reference is undefined or null, the parameter expression is still evaluated (once) and no error is thrown; the server evaluates neither',
	kind: 'runtime',
	html: '<div></div><div></div><div></div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['parameter', 'null'],
			['parameter', 'missing'],
			['parameter', 'optional']
		]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
