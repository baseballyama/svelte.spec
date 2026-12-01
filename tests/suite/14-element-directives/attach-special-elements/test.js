import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.special-elements"],
	description: "Attach tags on svelte:window, svelte:document and svelte:body are called with the window, the document and the body element",
	kind: 'runtime',
	html: '<p>x</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['window', true, false, false],
			['document', false, true, false],
			['body', false, false, true]
		]);
	}
});
