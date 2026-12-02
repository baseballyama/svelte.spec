import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.placement'],
	description: '$props.id() that is part of a larger initializer is rejected',
	kind: 'compile-error',
	error: { code: 'props_id_invalid_placement' }
});
