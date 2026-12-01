import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.element', 'ce.compile.no-define'],
	description: 'With the customElement compile option and no tag, Component.element is an HTMLElement subclass that is not defined, so user code can define it under any name (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		const element = instance.element;
		assert.equal(typeof element, 'function');
		assert.ok(element.prototype instanceof HTMLElement);
		// define() throws if the constructor is already registered under another name
		customElements.define('ce-t-element-without-tag', element);
		const el = document.createElement('ce-t-element-without-tag');
		assert.ok(el instanceof element);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>child</p>');
		el.remove();
	}
});
