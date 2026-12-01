import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.insert'],
	description: 'svelte:head content is inserted after the nodes already in document.head',
	kind: 'runtime',
	modes: ['client'],
	html: '',
	test({ document, assert }) {
		const meta = document.head.querySelector('meta[name="spec-test"]');
		const pre = document.head.querySelector('meta[name="pre-existing"]');
		try {
			assert.ok(pre.compareDocumentPosition(meta) & window.Node.DOCUMENT_POSITION_FOLLOWING);
		} finally {
			pre.remove();
		}
	}
});
