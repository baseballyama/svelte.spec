import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.get', 'ce.prop.set-before', 'ce.slot.children'],
	description: 'A property named children that the component does not declare reads the value that the creation of the instance stored for the default slot, also when a falsy value had been set before (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-prop-get-slot-children');
		el.children = 0;
		assert.equal(el.children, 0);
		el.append('text');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(typeof el.children, 'function');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<slot></slot>');
		el.remove();
	}
});
