import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.charref.no-other-decoding', 'markup.raw-text.content'],
	description: 'Character references in the data of a (preserved) comment and in the raw text of a nested style element are not decoded (client only, see the note on server output of preserved comments)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { preserveComments: true },
	test: ({ target, assert }) => {
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		const comment = [...div.childNodes].find((n) => n.nodeType === 8 && /** @type {Comment} */ (n).data !== '');
		assert.equal(/** @type {Comment} */ (comment).data, '&amp;&lt;');
		assert.equal(div.querySelector('style')?.textContent, 'p::after { content: "&amp;"; }');
	}
});
