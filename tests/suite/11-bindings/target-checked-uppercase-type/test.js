import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.attribute-names', 'bind.target.checked-type'],
	description: 'An attribute named TYPE is not the type attribute for the target rules, so bind:checked is rejected as if the input had no type',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
