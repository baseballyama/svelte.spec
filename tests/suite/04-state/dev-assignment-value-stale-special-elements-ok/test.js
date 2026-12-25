import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.assignment-value-stale-statement'],
	description: 'An assignment that is the body of an arrow function used as an event attribute of svelte:window, svelte:document or svelte:body does not warn (events are not dispatched on the server)',
	runtimeWarnings: [],
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	test({ target, window, flushSync }) {
		for (const button of target.querySelectorAll('button')) button.dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		flushSync();
	}
});
