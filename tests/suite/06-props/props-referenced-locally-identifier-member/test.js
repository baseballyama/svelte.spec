import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.referenced-locally'],
	description: 'Each top-level read of the identifier-form binding warns, as a destructuring source and as the object of a member chain (ported from validator/state-referenced-locally-props-identifier)',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally', 'state_referenced_locally']
});
