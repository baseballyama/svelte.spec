import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.referenced-locally'],
	description: 'Reads inside (nested) functions and top-level reads of a bindable prop do not warn',
	kind: 'compile',
	warnings: []
});
