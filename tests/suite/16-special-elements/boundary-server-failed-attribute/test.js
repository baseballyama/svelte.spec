import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.failed'],
	description: 'With transformError, server rendering uses a failed property given as an attribute',
	kind: 'ssr',
	html: '<div><p>fallback T x function</p></div>'
});
