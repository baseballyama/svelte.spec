import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.unknown-code', 'markup.ignore.legacy-code'],
	description: 'Unknown and legacy codes of a svelte-ignore comment in a Svelte module are reported',
	kind: 'compile-warning',
	warnings: ['unknown_code', 'legacy_code']
});
