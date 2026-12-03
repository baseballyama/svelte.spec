import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.svelte-element', 'ce.data.setter', 'ce.prop.set-sync'],
	description: 'Ported from custom-elements-samples/props: a valueless static attribute on a defined Svelte custom element reaches its setter as true (not "true" or ""), and props set on a hosted parent propagate to the nested host through its template (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-valueless-parent');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		await Promise.resolve();
		flushSync();
		const widget = el.shadowRoot.querySelector('ce-t-valueless-widget');
		const text = () => [...widget.shadowRoot.querySelectorAll('p')].map((p) => p.textContent);
		assert.deepEqual(text(), ['a,b,c', 'false boolean', 'true boolean']);
		assert.equal(widget.flag2, true);
		assert.equal(widget.hasAttribute('flag2'), false);
		el.items = ['d', 'e'];
		el.flagged = true;
		await Promise.resolve();
		flushSync();
		assert.deepEqual(text(), ['d,e', 'true boolean', 'true boolean']);
		el.remove();
	}
});
