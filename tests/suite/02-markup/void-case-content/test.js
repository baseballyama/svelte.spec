import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.void.case-sensitive', 'markup.element.create'],
	description: 'The content of a `bR` element, which is not a void element, is rendered in it (client only: the HTML parser gives a br element no content)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		const br = target.querySelector('div').firstChild;
		assert.equal(br.nodeName, 'BR');
		assert.equal(br.textContent, 'a');
		assert.equal(br.nextSibling.nodeValue, 'b');
	}
});
