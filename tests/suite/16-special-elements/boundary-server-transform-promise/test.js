import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.transform-promise'],
	description: 'In synchronous server rendering, a Promise returned by transformError is the runtime error await_invalid',
	kind: 'ssr',
	runtimeError: 'await_invalid'
});
