import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.children'],
	description: 'A child element with an empty slot attribute and a whitespace-only text child are default-slot children, so the instance receives a children prop; a host with only a named-slot child does not (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		host.innerHTML =
			'<ce-t-slot-boundaries><span slot=""></span></ce-t-slot-boundaries>' +
			'<ce-t-slot-boundaries> </ce-t-slot-boundaries>' +
			'<ce-t-slot-boundaries><span slot="a"></span></ce-t-slot-boundaries>';
		document.body.append(host);
		await Promise.resolve();
		const text = [...host.children].map((el) => el.shadowRoot.querySelector('p').textContent);
		assert.deepEqual(text, ['children', 'children', 'none']);
		host.remove();
	}
});
