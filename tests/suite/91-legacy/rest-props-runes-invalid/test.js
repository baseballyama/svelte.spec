import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.runes.rest-props-invalid'],
	description: '$$restProps in runes mode is rejected',
	kind: 'compile-error',
	error: { code: 'legacy_rest_props_invalid' }
});
