import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.children'],
	description: 'The children prop, once provided, stays in the stored prop values and is passed to instances created on later connections even when the host has no children any more; a host without children at the first connection gets it on a later connection if children were added (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const a = document.createElement('ce-t-slot-children-reconnect');
		a.append('text');
		const b = document.createElement('ce-t-slot-children-reconnect');
		document.body.append(a, b);
		await Promise.resolve();
		assert.htmlEqual(a.shadowRoot.innerHTML, '<p>has</p><slot></slot>');
		assert.htmlEqual(b.shadowRoot.innerHTML, '<p>none</p><slot></slot>');

		a.remove();
		b.remove();
		await Promise.resolve();
		a.replaceChildren();
		b.append('text');
		document.body.append(a, b);
		await Promise.resolve();
		assert.equal(a.childNodes.length, 0);
		assert.htmlEqual(a.shadowRoot.innerHTML, '<p>has</p><slot></slot>');
		assert.htmlEqual(b.shadowRoot.innerHTML, '<p>has</p><slot></slot>');
		a.remove();
		b.remove();
	}
});
