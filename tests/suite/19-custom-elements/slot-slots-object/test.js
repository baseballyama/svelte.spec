import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.slot.slots-object"],
	description: "In legacy mode $$slots contains the slot names for which the host had a child when the instance was created (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-slot-slots-object');
		const a = document.createElement('span');
		a.slot = 'a';
		const c = document.createElement('span');
		c.slot = 'c';
		el.append(a, c);
		const el2 = document.createElement('ce-t-slot-slots-object');
		el2.append(document.createElement('i'));
		document.body.append(el, el2);
		await Promise.resolve();
		assert.equal(el.shadowRoot.querySelector('p').textContent, 'a');
		assert.equal(el2.shadowRoot.querySelector('p').textContent, 'default');
		el.remove();
		el2.remove();
	}
});
