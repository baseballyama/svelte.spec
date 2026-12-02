import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.slots-object', 'ce.slot.native', 'ce.class.exports'],
	description: 'Ported from custom-elements-samples/$$slot: $$slots, readable in the instance script, lists the slots for which the host has children, and can render a native slot conditionally (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = `<ce-t-slots-conditional><span slot="a">hello world</span><span>bye</span><span>world</span></ce-t-slots-conditional><ce-t-slots-conditional><span slot="a">hello world</span><span slot="b">hello world</span><span>bye world</span></ce-t-slots-conditional>`;
		await Promise.resolve();
		const [a, b] = host.children;
		assert.htmlEqual(
			a.shadowRoot.innerHTML,
			'<slot></slot><slot name="a"></slot><p>$$slots: {"a":true,"default":true}</p><p>Slot b is not available</p>'
		);
		assert.htmlEqual(
			b.shadowRoot.innerHTML,
			'<slot></slot><slot name="a"></slot><p>$$slots: {"a":true,"b":true,"default":true}</p><div><slot name="b"></slot></div>'
		);
		assert.equal(a.getData(), '');
		assert.equal(b.getData(), 'foo');
		host.remove();
	}
});
