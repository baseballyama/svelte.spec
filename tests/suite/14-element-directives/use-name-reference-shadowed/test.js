import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'legacy.props.unused'],
	description: 'The name of a use: directive that is shadowed by an each block context or a snippet parameter refers to the inner binding, so an outer prop of the same name used nowhere else gets export_let_unused',
	kind: 'compile',
	warnings: ['export_let_unused']
});
