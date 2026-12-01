import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.runes.other-labels'],
	description: 'A top-level statement with a label other than $ is accepted in runes mode (near miss of legacy_reactive_statement_invalid)',
	kind: 'compile',
	warnings: []
});
