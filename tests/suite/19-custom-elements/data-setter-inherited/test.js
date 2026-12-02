import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter', 'ce.data.case'],
	description: 'Ported from runtime-legacy/attribute-custom-element-inheritance and attribute-casing-custom-element: setters inherited from a superclass of the element class are used, with the attribute name in its source case (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: false },
	html: '<ce-t-setter-inherited>Hello World!</ce-t-setter-inherited>',

	test({ assert, target }) {
		const el = target.querySelector('ce-t-setter-inherited');
		assert.equal(el.hasAttribute('text'), false);
		assert.equal(el.hasAttribute('camelcase'), false);
	}
});
