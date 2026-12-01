import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.runes-invalid'],
	description: '$$props in runes mode is rejected',
	kind: 'compile-error',
	error: { code: 'legacy_props_invalid' }
});
