import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.event', 'svelte-document.action', 'svelte-document.directives-allowed'],
	description: 'In legacy mode, on: directives and actions with a parameter on svelte:document receive the document',
	kind: 'runtime',
	html: '<output></output>',
	test({ target, document, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		document.dispatchEvent(new window.Event('visibilitychange'));
		target.click();
		flushSync();
		assert.equal(output.textContent, 'action:true,click');
	}
});
