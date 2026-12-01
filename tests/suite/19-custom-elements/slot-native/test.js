import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.slot.native"],
	description: "Slot elements render as native slot elements in the shadow root, to which the children of the host are assigned (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-slot-native');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<div><slot></slot><slot name="n"></slot></div>');
		const a = document.createElement('span');
		const b = document.createElement('span');
		b.slot = 'n';
		el.append(a, b);
		const [def, named] = el.shadowRoot.querySelectorAll('slot');
		assert.deepEqual(def.assignedNodes(), [a]);
		assert.deepEqual(named.assignedNodes(), [b]);
		el.remove();
	}
});
