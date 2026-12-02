import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.textarea'],
	description: 'Server rendering escapes the bound value of a textarea (from the Svelte test textarea-bind-value-escape)',
	kind: 'runtime',
	html: '<textarea></textarea>',
	ssrHtml: '<textarea>&lt;b&gt;&amp;amp;&lt;/b&gt;</textarea>',

	test({ target, assert }) {
		const [textarea] = target.querySelectorAll('textarea');
		assert.equal(textarea.value, '<b>&amp;</b>');
	}
});
