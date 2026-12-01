import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.slot.children"],
	description: "When the host has a default-slot child at creation time, the instance receives a children prop that renders a native slot element (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const with_child = document.createElement('ce-t-slot-children');
		with_child.append('text');
		const without = document.createElement('ce-t-slot-children');
		const named_only = document.createElement('ce-t-slot-children');
		const span = document.createElement('span');
		span.slot = 'other';
		named_only.append(span);
		document.body.append(with_child, without, named_only);
		await Promise.resolve();
		assert.htmlEqual(with_child.shadowRoot.innerHTML, '<p>has children</p><slot></slot><div><slot></slot></div>');
		assert.htmlEqual(without.shadowRoot.innerHTML, '<div><slot></slot></div>');
		assert.htmlEqual(named_only.shadowRoot.innerHTML, '<div><slot></slot></div>');
		with_child.remove();
		without.remove();
		named_only.remove();
	}
});
