import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.event.dispatcher", "ce.event.dispatcher-not-dom"],
	description: "Component events reach listeners added to the element before and after the instance exists, as CustomEvents, and are not dispatched as DOM events (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const parent = document.createElement('div');
		const el = document.createElement('ce-t-event-dispatcher');
		parent.append(el);
		const seen = [];
		el.addEventListener('greet', (e) => seen.push(['before', e instanceof CustomEvent, e.detail]));
		parent.addEventListener('greet', () => seen.push(['parent']));
		document.body.append(parent);
		await Promise.resolve();
		el.addEventListener('greet', (e) => seen.push(['after', e.detail]));
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(seen, [['before', true, 'hi'], ['after', 'hi']]);
		parent.remove();
	}
});
