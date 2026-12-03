import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'The identifier undefined counts as statically non-proxyable (step 3 of IsStaticallyNonProxyable)',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
