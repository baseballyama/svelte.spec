import { defineTest } from '#harness';

export default defineTest({
	spec: ['style.shorthand', 'legacy.props.unused'],
	description: 'A style: shorthand refers to the value of the await block, as style:color={color} does, so the prop that it shadows is unused',
	kind: 'compile-warning',
	compileOptions: { runes: false },
	warnings: ['export_let_unused']
});
