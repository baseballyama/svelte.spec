import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.native', 'ce.slot.fallback'],
	description: 'Ported from custom-elements-samples/$$slot-dynamic-content: children rendered by a parent template inside a host stay in the light DOM; the shadow root contains only native slots with their fallback, also after the children update (client and hydrate: when hydrating, the children of the upgraded host, whose shadow root already exists, are hydrated; no server mode: shadow roots exist only on the client)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: false, accessors: true },
	props: { name: 'slot' },

	async test({ assert, target, instance, flushSync }) {
		await Promise.resolve();
		await Promise.resolve();
		const ce = target.querySelector('ce-t-slot-widget');
		const expected = '<slot>fallback</slot><slot name="named"><p>named fallback</p></slot>';
		assert.htmlEqual(ce.shadowRoot.innerHTML, expected);
		assert.htmlEqual(ce.innerHTML, '<p>default slot</p>');
		instance.name = 'slot2';
		flushSync();
		assert.htmlEqual(ce.shadowRoot.innerHTML, expected);
		assert.htmlEqual(ce.innerHTML, '<p>default slot2</p>');
		assert.equal(ce.shadowRoot.querySelector('slot').assignedNodes().filter((n) => n.nodeType === 1).length, 1);
	}
});
