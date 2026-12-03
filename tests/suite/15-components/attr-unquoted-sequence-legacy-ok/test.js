import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression'],
	description: 'In legacy mode, an unquoted attribute value of several chunks on a component element is not an error',
	kind: 'compile',
	compileOptions: { runes: false }
});
