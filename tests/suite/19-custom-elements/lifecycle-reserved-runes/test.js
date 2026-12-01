import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.reserved'],
	description: 'In runes mode, a $props() identifier of a hosted instance contains the attributes and the children prop, but not the reserved entries that carry slots and the host (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-reserved-runes id="i">text</ce-t-reserved-runes>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>["children","id"] false false</p><slot></slot>');
		host.remove();
	}
});
