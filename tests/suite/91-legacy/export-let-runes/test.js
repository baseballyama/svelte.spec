import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.runes-invalid'],
	description: 'export let in runes mode is rejected',
	kind: 'compile-error',
	error: { code: 'legacy_export_invalid' }
});
