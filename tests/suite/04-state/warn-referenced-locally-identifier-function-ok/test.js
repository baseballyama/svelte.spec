import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally-object'],
	description: 'Near miss: an identifier bound to a function declaration is not statically non-proxyable (step 4 of IsStaticallyNonProxyable), so reading the state variable does not warn',
	kind: 'compile',
	warnings: []
});
