import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'legacy.props.unused'],
	description: 'The name of a use: directive counts as a reference to the binding it resolves to: props used only as action names (plain or as the object of a member name) get no export_let_unused warning',
	kind: 'compile',
	warnings: []
});
