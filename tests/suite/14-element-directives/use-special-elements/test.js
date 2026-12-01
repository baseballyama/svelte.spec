import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.special-elements"],
	description: "use: on svelte:window, svelte:document and svelte:body calls the action with the window, the document and the body element",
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
