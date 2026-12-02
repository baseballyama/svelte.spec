import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.diag.runtime-warning.dev-only', 'conformance.runtime.no-other-warnings'],
	description: 'A development-only runtime warning is not emitted in production mode',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>x</p>',
	runtimeWarnings: []
});
