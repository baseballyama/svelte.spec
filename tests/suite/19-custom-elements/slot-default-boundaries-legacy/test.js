import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.slots-object'],
	description: 'In legacy mode, a child element with an empty slot attribute and a whitespace-only text child both count as children of the default slot in $$slots (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const host = document.createElement('div');
		host.innerHTML =
			'<ce-t-slot-boundaries-legacy><span slot=""></span></ce-t-slot-boundaries-legacy>' +
			'<ce-t-slot-boundaries-legacy> </ce-t-slot-boundaries-legacy>' +
			'<ce-t-slot-boundaries-legacy><span slot="a"></span> </ce-t-slot-boundaries-legacy>' +
			'<ce-t-slot-boundaries-legacy><span slot="a"></span></ce-t-slot-boundaries-legacy>' +
			'<ce-t-slot-boundaries-legacy></ce-t-slot-boundaries-legacy>';
		document.body.append(host);
		await Promise.resolve();
		const text = [...host.children].map((el) => el.shadowRoot.querySelector('p').textContent);
		assert.deepEqual(text, ['default', 'default', 'a,default', 'a', '']);
		host.remove();
	}
});
