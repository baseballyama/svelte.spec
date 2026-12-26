import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.after-bindings', 'svelte-window.event'],
	description:
		'The listener of an event attribute of svelte:window is added before those of its bindings, so the handler sees the value from before the event (no server mode: nothing is dispatched there)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, logs, window }) {
		const before = window.innerWidth;
		try {
			window.innerWidth = before + 1;
			window.dispatchEvent(new window.Event('resize'));
			flushSync();
			assert.deepEqual(logs, [before]);
			assert.htmlEqual(target.innerHTML, `<p>${before + 1}</p>`);
		} finally {
			window.innerWidth = before;
		}
	}
});
