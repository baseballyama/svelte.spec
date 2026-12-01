import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.set', 'bind.content.input-event', 'bind.server.content'],
	description: 'bind:textContent sets textContent (the children are replaced) and reads it back on input; the server renders it escaped',
	kind: 'runtime',
	ssrHtml: '<div contenteditable>&lt;b&gt;not bold&lt;/b&gt;</div><output>&lt;b&gt;not bold&lt;/b&gt;</output>',

	test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('div');
		const [output] = target.querySelectorAll('output');
		assert.equal(div.textContent, '<b>not bold</b>');
		assert.equal(div.children.length, 0);
		div.textContent = 'typed';
		div.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'typed');
	}
});
