import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.classify.slot-shadowroot'],
	description: 'A slot element inside an element with a shadowrootmode attribute is a regular element (a DOM slot element), with no warning in runes mode',
	kind: 'runtime',
	warnings: [],
	test: ({ target, assert }) => {
		const template = /** @type {HTMLTemplateElement} */ (target.querySelector('template'));
		const slot = template.content.querySelector('p > slot');
		assert.ok(slot);
		assert.equal(slot.namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
