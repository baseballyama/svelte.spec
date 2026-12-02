import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'api.hydrate.recover-cleanup', 'hydrate.mismatch.trailing'],
	description: 'When hydration fails because the HTML parser moved a nested p out of its parent, so that nodes follow the content of the root instance, and hydrate recovers by mounting, the listeners of svelte:window, svelte:document and svelte:body added by the failed attempt are removed: one click runs each handler once (port of runtime-runes/event-global-hydration-error-cleanup; hydrate only: the server output is invalid HTML)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	test({ target, assert, logs, flushSync }) {
		target.click();
		flushSync();
		assert.deepEqual(logs, ['body', 'document', 'window']);
	}
});
