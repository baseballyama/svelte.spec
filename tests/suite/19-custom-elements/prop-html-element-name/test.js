import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-sync', 'ce.prop.get'],
	description: 'A declared prop named like a property of HTMLElement (title) replaces that property on the element: setting it updates the instance synchronously and does not set the title attribute (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-prop-title');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>none</p>');
		el.title = 'T';
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>T</p>');
		assert.equal(el.title, 'T');
		assert.equal(el.hasAttribute('title'), false);
		el.remove();
	}
});
