import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.unmarked.declaration-tag', 'source.export.reexport-not-local'],
	description: 'An export specifier with a from clause does not mark a legacy component, even if a let binding has the same name',
	kind: 'compile',
	warnings: []
});
