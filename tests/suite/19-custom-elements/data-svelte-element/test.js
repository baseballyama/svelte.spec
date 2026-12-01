import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.svelte-element"],
	description: "A Svelte custom element in a template receives declared props as properties, with values of any type unchanged (client only: shadow roots exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-svelte-element');
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1 false function</p>');
		assert.equal(el.hasAttribute('obj'), false);
	}
});
