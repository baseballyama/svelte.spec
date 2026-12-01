import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.placement'],
	description: '$props.id() as the object of a member expression is rejected',
	kind: 'compile-error',
	error: { code: 'props_id_invalid_placement' }
});
