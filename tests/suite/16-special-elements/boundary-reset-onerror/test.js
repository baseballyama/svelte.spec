import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-onerror'],
	description: 'Calling reset synchronously in onerror throws svelte_boundary_reset_onerror, which propagates when there is no enclosing boundary',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button>',
	runtimeError: { client: 'svelte_boundary_reset_onerror', hydrate: 'svelte_boundary_reset_onerror' },
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
