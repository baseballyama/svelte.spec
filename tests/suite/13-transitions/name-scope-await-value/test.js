import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.name.member', 'legacy.props.unused'],
	description: 'The name of a transition refers to the value of the await block, so the prop that it shadows is unused',
	kind: 'compile-warning',
	compileOptions: { runes: false },
	warnings: ['export_let_unused']
});
