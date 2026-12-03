import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.slots-object', 'ce.slot.children'],
	description: 'In legacy mode, an instance created on a later connection receives the stored children prop, so $$slots has default although the host no longer has a child (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const el = document.createElement('ce-t-slot-recreated-legacy');
		el.append('x');
		document.body.append(el);
		await Promise.resolve();
		const first = el.shadowRoot.querySelector('p');
		assert.equal(first.textContent, 'default');
		el.firstChild.remove();
		el.remove();
		await Promise.resolve();
		await Promise.resolve();
		document.body.append(el);
		await Promise.resolve();
		const second = el.shadowRoot.querySelector('p');
		assert.notEqual(second, first);
		assert.equal(el.childNodes.length, 0);
		assert.equal(second.textContent, 'default');
		el.remove();
	}
});
