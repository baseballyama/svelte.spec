import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes', 'ce.attr.type-boolean'],
	description: 'When the props configuration contains a key twice, only the last property counts, at the position of the first (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-props-duplicate-key a="1" x="2" b="3"></ce-t-props-duplicate-key>';
		await Promise.resolve();
		assert.htmlEqual(host.firstChild.shadowRoot.innerHTML, '<p>[true,"3"]</p>');
		assert.deepEqual(host.firstChild.constructor.observedAttributes, ['a', 'b']);
		host.remove();
	}
});
