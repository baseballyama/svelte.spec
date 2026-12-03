import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.upgrade', 'ce.lifecycle.attributes', 'ce.attr.change-before'],
	description: 'When an element has both an observed attribute and a pre-upgrade own property for the same prop, the attribute value (stored at upgrade) is the initial prop value, even though the property was written after the attribute (what happens to the own property afterwards is not tested, see the NOTE after step 9 of connectedCallback; client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-upgrade-attr-wins></ce-t-upgrade-attr-wins>';
		const el = host.firstChild;
		el.setAttribute('value', 'attr');
		el.value = 'own';
		customElements.define('ce-t-upgrade-attr-wins', instance.element);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>attr</p>');
		host.remove();
	}
});
