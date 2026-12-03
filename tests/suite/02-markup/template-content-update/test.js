import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.template.content'],
	description: 'Expression tags and blocks in the content of a template element are instantiated into its template contents and updated there',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const template = /** @type {HTMLTemplateElement} */ (target.querySelector('template'));
		assert.equal(template.childNodes.length, 0);
		assert.equal(template.content.querySelector('p')?.textContent, '0');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(template.content.querySelector('p')?.textContent, '1');
		assert.equal(template.content.querySelector('b')?.textContent, 'more');
		assert.equal(template.childNodes.length, 0);
	}
});
