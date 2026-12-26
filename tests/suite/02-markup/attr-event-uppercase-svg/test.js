import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.event-uppercase', 'attr.runtime.case'],
	description: 'On an SVG element ONCLICK keeps its case, so it names no property and the function is not assigned as an event handler (client only: the HTML parser lowercases the name in the server output)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		const g = target.querySelector('g');
		assert.equal(g.onclick ?? null, null);
		assert.equal(g.getAttributeNames().includes('ONCLICK'), true);
	}
});
