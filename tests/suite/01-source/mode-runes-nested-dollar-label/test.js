import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.runes.nested-dollar-label'],
	description: 'A $ label inside a function is an ordinary labelled statement in runes mode (near miss of legacy_reactive_statement_invalid)',
	kind: 'compile',
	warnings: []
});
