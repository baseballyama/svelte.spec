import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.children'],
	description: 'A stored children value that is falsy (here null, set through the children property) is replaced by the slot snippet when the host has a default-slot child (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-slot-children-falsy');
		el.children = null;
		el.append('text');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>function</p><slot></slot>');
		el.remove();
	}
});
