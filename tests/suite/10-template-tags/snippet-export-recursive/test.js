import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.export.valid'],
	description: 'A snippet that renders another exportable top-level snippet, and a recursive snippet, can be exported and rendered in development mode without errors (ported from runtime-runes/snippet-hoisted-module and snippet-hoisted-module-2)',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>hello</p><p>2-1-0</p>'
});
