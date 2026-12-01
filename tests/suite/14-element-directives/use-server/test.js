import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.server"],
	description: "Server rendering does not call actions nor evaluate the action reference or the parameter expression",
	kind: 'runtime',
	html: '<div>content</div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['evaluated', 1], 'action reference evaluated', 'action called']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
