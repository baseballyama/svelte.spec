import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.legacy-table', 'markup.ignore.legacy-list'],
	description: 'In legacy mode the Svelte 4 code module-script-reactive-declaration suppresses the warning that replaced it, reactive_declaration_module_script_dependency (expected failure: the table of the reference still maps the word to an earlier name of the warning)',
	kind: 'compile',
	warnings: []
});
