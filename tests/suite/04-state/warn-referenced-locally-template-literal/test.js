import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'A template literal counts as statically non-proxyable (step 2 of IsStaticallyNonProxyable)',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
