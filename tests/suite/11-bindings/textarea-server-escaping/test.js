import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.textarea'],
	description: 'Server rendering escapes the bound value of a textarea (from the Svelte test textarea-bind-value-escape)',
	kind: 'runtime',
	ssrHtml: '<textarea>&lt;b&gt;&amp;amp;&lt;/b&gt;</textarea>',

	test({ target, assert, mode }) {
		// when a hydrated control loses its server-rendered value/checked/text default is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<textarea></textarea>');
		const [textarea] = target.querySelectorAll('textarea');
		assert.equal(textarea.value, '<b>&amp;</b>');
	}
});
