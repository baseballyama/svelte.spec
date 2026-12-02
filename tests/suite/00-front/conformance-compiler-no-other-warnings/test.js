import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.no-other-warnings'],
	description: 'A warning with a code defined by this document is not reported where its condition does not apply (the img has an alt attribute)',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
