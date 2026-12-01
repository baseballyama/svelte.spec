import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.referenced-locally'],
	description: 'Reading a bindable prop at the top level does not warn',
	kind: 'compile',
	warnings: []
});
