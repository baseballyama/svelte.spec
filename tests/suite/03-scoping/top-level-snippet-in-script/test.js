import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet"],
	description: "Snippets at the top level of the template are visible in the instance script before it runs",
	kind: 'runtime',
	html: "<p>plain</p><p>hello world</p>",

	test({ assert, logs }) {
		assert.deepEqual(logs, [['function', 'function']]);
	}
});
