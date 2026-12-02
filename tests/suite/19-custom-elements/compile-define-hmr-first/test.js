import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.define-hmr', 'ce.compile.define', 'ce.compile.element'],
	description: 'With the hmr option, a tag that is not yet defined is defined as usual with Component.element (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, hmr: true },

	async test({ assert, instance }) {
		assert.equal(typeof instance.element, 'function');
		assert.equal(customElements.get('ce-t-define-hmr-first'), instance.element);
		const el = document.createElement('ce-t-define-hmr-first');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>child</p>');
		el.remove();
	}
});
