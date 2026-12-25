import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-case'],
	description: 'The flag I of an attribute selector is the flag i',
	kind: 'compile',
	warnings: []
});
