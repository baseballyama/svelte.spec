import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.slot.fallback"],
	description: "The fallback content of a slot element becomes the children of the native slot element (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-slot-fallback');
		el.append(document.createElement('b'));
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<slot><em>fallback</em></slot>');
		el.remove();
	}
});
