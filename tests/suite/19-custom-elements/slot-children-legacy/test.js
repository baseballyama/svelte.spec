import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.children', 'ce.lifecycle.reserved'],
	description: 'In legacy mode, a declared children prop of a hosted instance receives the slot snippet when the host has a default-slot child, although $$props does not contain children; without such a child it is not provided (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-slot-children-legacy>text</ce-t-slot-children-legacy><ce-t-slot-children-legacy></ce-t-slot-children-legacy>';
		const [a, b] = host.children;
		await Promise.resolve();
		assert.htmlEqual(a.shadowRoot.innerHTML, '<p>function undefined</p><slot></slot>');
		assert.htmlEqual(b.shadowRoot.innerHTML, '<p>undefined undefined</p><slot></slot>');
		host.remove();
	}
});
