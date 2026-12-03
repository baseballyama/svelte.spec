import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'A unary expression counts as statically non-proxyable (step 2 of IsStaticallyNonProxyable)',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally', 'state_referenced_locally']
});
