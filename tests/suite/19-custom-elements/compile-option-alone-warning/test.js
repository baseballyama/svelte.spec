import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.option-alone'],
	description: 'A customElement tag in svelte:options without the customElement compile option compiles with the warning options_missing_custom_element',
	kind: 'compile-warning',
	compileOptions: { customElement: false },
	warnings: ['options_missing_custom_element']
});
