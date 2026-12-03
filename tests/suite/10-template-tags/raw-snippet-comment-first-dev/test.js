import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.raw.single-element'],
	description: 'In development mode, a raw snippet whose HTML starts with a comment emits invalid_raw_snippet_render (ported from runtime-runes/create-raw-snippet-invalid-render; what is inserted is implementation-defined). Hydrate mode is excluded: the server outputs the comment first, so what hydration adopts is the implementation-defined case of Annex E and the reference also reports hydration_mismatch',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { dev: true },
	runtimeWarnings: ['invalid_raw_snippet_render']
});
