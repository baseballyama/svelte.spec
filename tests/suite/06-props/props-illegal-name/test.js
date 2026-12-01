import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-name'],
	description: 'A prop name starting with $$ is rejected',
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
