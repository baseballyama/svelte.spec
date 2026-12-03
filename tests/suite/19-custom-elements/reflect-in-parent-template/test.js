import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.update', 'ce.reflect.plain', 'ce.data.svelte-element', 'ce.prop.set-sync'],
	description: 'Ported from runtime-legacy/flush-sync-each-block: when a parent template sets a reflected prop of a host during the microtask flush, the host and its reflected attribute are updated and the rest of the parent update is not lost (no server mode: hosted instances exist only on the client)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: false },

	async test({ assert, target, tick }) {
		await tick();
		const el = target.querySelector('ce-t-reflect-inner');
		assert.equal(el.getAttribute('value'), '1');
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><ce-t-reflect-inner value="2"></ce-t-reflect-inner> 2');
		assert.equal(el.shadowRoot.textContent.trim(), '2');
		assert.equal(el.value, 2);
	}
});
