import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.syntax"],
	description: "A quoted single expression value passes the value of the expression, not a String",
	kind: 'runtime',
	html: '<div></div><div></div><div></div>',
	test({ logs, assert }) {
		assert.deepEqual(logs, [['number', 42], ['number', 42], ['number', 42]]);
	},
	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
