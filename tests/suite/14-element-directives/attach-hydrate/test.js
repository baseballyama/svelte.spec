import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.hydrate"],
	description: "During hydration attachments are called with the elements that the server rendered",
	kind: 'runtime',
	html: '<p>server</p>',
	test({ assert, logs, mode }) {
		assert.deepEqual(logs, [['same node', mode === 'hydrate']]);
	}
});
