import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.runes-invalid'],
	description: '$$restProps in runes mode is rejected',
	kind: 'compile-error',
	error: { code: 'legacy_rest_props_invalid' }
});
