import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.svelte-element"],
	description: "A Svelte custom element in a template receives declared props as properties, with values of any type unchanged; when hydrating, the host upgraded with the serialized server attributes still receives the client values (no server mode: shadow roots exist only on the client)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-svelte-element');
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1 boolean false function</p>');
		// When hydrating, the attribute rendered by the server is left as it is (not specified).
		if (mode === 'client') assert.equal(el.hasAttribute('obj'), false);
	}
});
