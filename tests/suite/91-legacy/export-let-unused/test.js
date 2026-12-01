import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused'],
	description: 'A prop that is never referenced in the component is warned about with export_let_unused (once per prop); export const is not',
	kind: 'compile-warning',
	warnings: ['export_let_unused', 'export_let_unused', 'export_let_unused']
});
