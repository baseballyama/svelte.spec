import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-open'],
	description: 'The name open of the attribute selector is compared ASCII case-insensitively: [OPEN], [Open] and DETAILS[OPEN] might match details and dialog elements without an open attribute',
	kind: 'compile',
	warnings: []
});
