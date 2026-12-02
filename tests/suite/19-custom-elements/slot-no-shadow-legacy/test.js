import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.no-shadow', 'ce.class.shadow-none', 'ce.lifecycle.target'],
	description: 'Ported from custom-elements-samples/no-shadow-dom: without a shadow root, a slot for which the host has a child is an empty native slot after the children, and a slot without children renders its fallback in place (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-slot-no-shadow-legacy name="world"><span>slotted</span></ce-t-slot-no-shadow-legacy>';
		await Promise.resolve();
		const el = host.firstChild;
		assert.equal(el.name, 'world');
		assert.equal(el.shadowRoot, null);
		assert.htmlEqual(el.innerHTML, '<span>slotted</span><h1>Hello world!</h1><slot></slot><i>other fallback</i>');
		host.remove();
	}
});
