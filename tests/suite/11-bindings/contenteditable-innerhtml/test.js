import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.set', 'bind.content.input-event', 'bind.server.content'],
	description: 'bind:innerHTML writes the stringified bound value to innerHTML and reads innerHTML back on input; the server renders it unescaped',
	kind: 'runtime',
	ssrHtml: '<div contenteditable="true"><b>bold</b> &amp; text</div><button>number</button><output>&lt;b&gt;bold&lt;/b&gt; &amp;amp; text</output>',

	test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('div');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(div.innerHTML, '<b>bold</b> &amp; text');

		div.innerHTML = '<i>x</i>';
		div.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, '<i>x</i>');

		button.click();
		flushSync();
		assert.equal(div.innerHTML, '42');
	}
});
