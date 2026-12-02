import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused'],
	description: 'An unused prop declared by an export specifier is warned about; exported functions and classes are not',
	kind: 'compile-warning',
	warnings: ['export_let_unused']
});
