import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.warn.referenced-locally', 'state.warn.referenced-locally-inspect'],
	description: 'A read of a binding of a declaration tag inside the arguments of $inspect in a const tag of the same fragment does not cause state_referenced_locally',
	kind: 'compile',
	warnings: []
});
