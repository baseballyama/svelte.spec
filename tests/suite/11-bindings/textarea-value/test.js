import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.textarea', 'bind.server.textarea'],
	description: 'bind:value on textarea binds its value; the server renders the bound value as escaped content instead of the children',
	kind: 'runtime',
	ssrHtml: '<textarea>a &lt;b&gt; &amp; c</textarea><output>a &lt;b&gt; &amp; c</output>',

	test({ target, assert, flushSync }) {
		const [textarea] = target.querySelectorAll('textarea');
		const [output] = target.querySelectorAll('output');
		assert.equal(textarea.value, 'a <b> & c');
		textarea.value = 'z';
		textarea.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'z');
	}
});
