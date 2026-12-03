import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.export.instance-specifier', 'derived.export'],
	description: 'Export specifiers of derived variables (const and let, with and without renaming) in the instance script of a component compile without errors or warnings',
	kind: 'compile',
	warnings: []
});
