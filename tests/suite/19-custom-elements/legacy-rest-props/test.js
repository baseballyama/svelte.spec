import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.unknown-attributes', 'ce.lifecycle.reserved'],
	description: 'In legacy mode, $$props and $$restProps of a hosted instance contain unknown attributes but none of the reserved entries that carry slots and the host (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-legacy-rest name="n" id="i"><span slot="a">x</span></ce-t-legacy-rest>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n ["name","id"] {"id":"i"} ["a"]</p><slot name="a"></slot>');
		host.remove();
	}
});
