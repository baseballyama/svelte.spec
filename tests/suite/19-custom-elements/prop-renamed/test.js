import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes', 'ce.prop.get', 'ce.prop.set-sync'],
	description: 'The name of a renamed prop (let { foo: bar } = $props()) is its property key: the attribute and the element property are foo, and bar is not a property of the element (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		assert.deepEqual(instance.element.observedAttributes, ['foo']);
		assert.equal('bar' in instance.element.prototype, false);
		const el = document.createElement('ce-t-prop-renamed');
		el.setAttribute('foo', '1');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1</p>');
		el.foo = '2';
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>2</p>');
		assert.equal(el.foo, '2');
		assert.equal(el.bar, undefined);
		el.remove();
	}
});
