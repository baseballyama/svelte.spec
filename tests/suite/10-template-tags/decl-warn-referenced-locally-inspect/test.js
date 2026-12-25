import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.warn.referenced-locally', 'state.warn.referenced-locally-inspect'],
	description: 'A read inside the arguments of $inspect in a declaration tag does not cause state_referenced_locally',
	kind: 'compile',
	warnings: []
});
