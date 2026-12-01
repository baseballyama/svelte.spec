import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.special.failed-mount-teardown'],
	description: 'When hydration fails on a mismatch (a p inside a p, which the HTML parser splits) and recovers by rendering on the client, each svelte:window, svelte:document and svelte:body handler is attached once. Hydrate only: the mismatch exists only for server-rendered HTML.',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	test({ assert, logs, document, window }) {
		document.body.dispatchEvent(new window.Event('ping', { bubbles: true }));
		assert.deepEqual(logs, ['body', 'document', 'window']);
	}
});
