import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.accept', 'conformance.compiler.no-other-warnings'],
	description: 'A well-formed runes-mode component compiles without errors or warnings',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
