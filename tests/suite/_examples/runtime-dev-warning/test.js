import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.runtime-warning'],
	description: '$state.snapshot of an uncloneable value emits a runtime warning in dev mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>x</p>',
	runtimeWarnings: ['state_snapshot_uncloneable']
});
