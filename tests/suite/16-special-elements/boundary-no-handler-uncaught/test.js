import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.no-handler'],
	description: 'Without any boundary able to handle it, the error propagates out of mount and render',
	kind: 'runtime',
	modes: ['client', 'server'],
	runtimeError: 'spec_render_error'
});
