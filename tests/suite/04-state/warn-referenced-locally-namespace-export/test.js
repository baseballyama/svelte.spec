import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'The exported name of export * as s from is no read of a state variable s',
	kind: 'compile',
	warnings: []
});
