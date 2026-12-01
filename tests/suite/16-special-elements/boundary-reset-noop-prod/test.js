import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-noop'],
	description: 'The svelte_boundary_reset_noop warning is also emitted in production mode (client only)',
	kind: 'runtime',
	modes: ['client'],
	runtimeWarnings: ['svelte_boundary_reset_noop'],
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
