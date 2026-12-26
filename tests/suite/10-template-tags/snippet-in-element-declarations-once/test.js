import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.evaluate-once'],
	description: 'The initializer of a declaration tag is evaluated once when an element of the same fragment contains a snippet block (expected failure: the reference evaluates it a second time in the element)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div><i>a</i></div>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['a']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['a']);
	}
});
