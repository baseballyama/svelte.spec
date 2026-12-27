import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.module.store-subscription'],
	description: 'The exported name of export * as $s from is no reference $s: it is not rejected as a store subscription',
	kind: 'compile',
	warnings: []
});
