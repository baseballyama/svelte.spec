import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.undefined-object', 'ce.data.undefined-primitive', 'ce.data.is-attribute', 'ce.data.setter', 'ce.data.spread'],
	description: 'Ported from runtime-runes/custom-element-attributes: on undefined custom elements (by name or is) strings become attributes and objects properties; a static text attribute of a defined element with a setter, also one given by spread or on a customized built-in, goes through the setter (client only: the server has no registry)',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, target }) {
		const my_element = target.querySelector('ce-t-undefined-element');
		assert.equal(my_element.getAttribute('string'), 'test');
		assert.equal(my_element.hasAttribute('object'), false);
		assert.deepEqual(my_element.object, { test: true });
		const link = target.querySelector('a');
		assert.equal(link.getAttribute('string'), 'test');
		assert.equal(link.hasAttribute('object'), false);
		assert.deepEqual(link.object, { test: true });
		const [value1, value2] = target.querySelectorAll('ce-t-value-element');
		assert.equal(value1.shadowRoot.innerHTML, '<span>test</span>');
		assert.equal(value1.hasAttribute('value'), false);
		assert.equal(value2.shadowRoot.innerHTML, '<span>test</span>');
		const builtin = target.querySelector('div');
		assert.equal(builtin.shadowRoot.innerHTML, '<span>test</span>');
		assert.equal(builtin.hasAttribute('value'), false);
	}
});
