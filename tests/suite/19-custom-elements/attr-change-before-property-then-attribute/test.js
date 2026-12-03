import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.change-before', 'ce.lifecycle.attributes'],
	description: 'Before the instance is created, a property assignment followed by setAttribute of the same prop stores the attribute value: the later write wins, whichever kind it is (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-prop-then-attr');
		el.a = 'prop';
		el.setAttribute('a', 'attr');
		assert.equal(el.a, 'attr');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>attr</p>');
		el.remove();
	}
});
