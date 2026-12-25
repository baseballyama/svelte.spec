import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'legacy.props.unused'],
	description: 'The name of an action refers to the context of the each block, so the prop that it shadows is unused',
	kind: 'compile-warning',
	compileOptions: { runes: false },
	warnings: ['export_let_unused']
});
