import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.event', 'svelte-body.event.non-bubbling', 'svelte-body.directives-allowed'],
	description: 'In legacy mode, on: directives of svelte:body listen on the body element, including for non-bubbling events',
	kind: 'runtime',
	html: '<output></output>',
	test({ target, document, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		document.body.dispatchEvent(new window.Event('mouseenter'));
		document.body.dispatchEvent(new window.Event('mouseleave'));
		flushSync();
		assert.equal(output.textContent, 'enter,leave');
	}
});
