import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.able'],
	description: 'A boundary whose onerror and failed properties are both falsy (not only nullish) is not able to handle errors: the error propagates',
	kind: 'runtime',
	modes: ['client', 'server'],
	runtimeError: 'spec_render_error'
});
