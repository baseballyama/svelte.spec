import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.special-elements"],
	description: "Attach tags on svelte:window, svelte:document and svelte:body are called with the window, the document and the body element",
	kind: 'runtime',
	html: '<p>x</p>',
	test({ assert, logs }) {
		// the relative order of the three setups is implementation-defined (Annex E)
		const sorted = [...logs].sort((a, b) => String(a[0]).localeCompare(String(b[0])));
		assert.deepEqual(sorted, [
			['body', false, false, true],
			['document', false, true, false],
			['window', true, false, false]
		]);
	}
});
