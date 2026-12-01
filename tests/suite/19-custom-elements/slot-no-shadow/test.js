import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.slot.no-shadow"],
	description: "Without a shadow root, a slot with a child renders an empty native slot element and any other slot renders its fallback in place (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-slot-no-shadow');
		const span = document.createElement('span');
		span.slot = 'a';
		span.textContent = 'x';
		el.append(span);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.innerHTML, '<span slot="a">x</span><slot name="a"></slot><i>fb</i>');
		el.remove();
	}
});
