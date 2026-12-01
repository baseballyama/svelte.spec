import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.define', 'ce.compile.element'],
	description: 'A tag in the customElement object is defined in customElements with Component.element when the module is evaluated (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		assert.equal(customElements.get('ce-t-define-tag'), instance.element);
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-define-tag></ce-t-define-tag>';
		await Promise.resolve();
		assert.htmlEqual(host.firstChild.shadowRoot.innerHTML, '<p>child</p>');
		host.remove();
	}
});
