import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.reserved', 'ce.lifecycle.unknown-attributes', 'ce.slot.slots-object'],
	description: 'In legacy mode, a host with a default-slot child gives $$props and $$restProps the attributes only: neither the children prop nor the reserved entries that carry slots and the host (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-legacy-default-slot-props name="n" id="i">text</ce-t-legacy-default-slot-props>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n ["name","id"] ["id"] undefined ["default"]</p><slot></slot>');
		host.remove();
	}
});
