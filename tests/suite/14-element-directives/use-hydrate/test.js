import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.hydrate"],
	description: "During hydration the action is called with the element that the server rendered",
	kind: 'runtime',
	html: '<p>server</p>',
	test({ assert, logs, mode }) {
		assert.deepEqual(logs, [['same node', mode === 'hydrate']]);
	}
});
