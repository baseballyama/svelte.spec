import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.destroy'],
	description: 'Mounting and destroying a component with head content repeatedly leaves document.head with the nodes it had before, including any anchor nodes the implementation inserted',
	kind: 'runtime',
	test({ target, document, flushSync, assert }) {
		const initial = document.head.childNodes.length;
		const button = target.querySelector('button');
		for (let i = 0; i < 3; i++) {
			button.click();
			flushSync();
			assert.equal(document.head.querySelectorAll('meta[name="spec-test"]').length, 1);
			button.click();
			flushSync();
			assert.equal(document.head.childNodes.length, initial);
		}
	}
});
