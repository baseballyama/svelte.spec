import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.event'],
	description: 'An event that bubbles from an element of the component reaches the document listener of svelte:document, with the document as currentTarget',
	kind: 'runtime',
	html: '<input><output></output>',
	test({ target, document, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		target.querySelector('input').dispatchEvent(new window.KeyboardEvent('keydown', { key: 'a', bubbles: true }));
		document.dispatchEvent(new window.KeyboardEvent('keydown', { key: 'b' }));
		window.dispatchEvent(new window.KeyboardEvent('keydown', { key: 'c' }));
		flushSync();
		assert.equal(output.textContent, 'a:true,b:true');
	}
});
