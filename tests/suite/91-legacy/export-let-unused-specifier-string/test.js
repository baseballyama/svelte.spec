import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused', 'legacy.props.specifier'],
	description: 'An unused prop whose name is given by a string literal in the export specifier causes export_let_unused',
	kind: 'compile-warning',
	warnings: ['export_let_unused']
});
