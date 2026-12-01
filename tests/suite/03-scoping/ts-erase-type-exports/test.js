import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.imports'],
	description: 'export type * from, export type * as, and type-only export specifiers are removed, so the modules they name are not loaded by them',
	kind: 'runtime',
	html: '<p>x</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, []);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
