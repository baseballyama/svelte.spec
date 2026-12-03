import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-scope', 'snippet.export.invalid'],
	description: 'In legacy mode $$restProps is a binding of the instance scope, so an exported snippet that references it is rejected with snippet_invalid_export',
	kind: 'compile-error',
	error: { code: 'snippet_invalid_export' }
});
