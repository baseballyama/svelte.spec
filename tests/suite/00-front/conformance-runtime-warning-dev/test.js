import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.warning-code', 'conformance.diag.runtime-warning', 'conformance.profile.dev-diagnostics'],
	description: 'A development-only runtime warning is emitted with its code in development mode',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	html: '<p>x</p>',
	runtimeWarnings: ['state_snapshot_uncloneable']
});
