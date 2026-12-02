import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.null', 'ce.compile.element', 'ce.compile.no-define'],
	description: 'customElement={null} does not prevent the customElement compile option from making the component a custom element component; with no tag, nothing is defined but Component.element can be registered by user code (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		assert.equal(typeof instance.element, 'function');
		assert.ok(Object.prototype.isPrototypeOf.call(HTMLElement.prototype, instance.element.prototype));
		customElements.define('ce-t-null-with-option', instance.element);
		const el = document.createElement('ce-t-null-with-option');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>hello world</p>');
		el.remove();
	}
});
