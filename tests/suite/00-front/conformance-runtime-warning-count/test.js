import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.warning-code'],
	description: 'A required runtime warning is emitted once for each occurrence of its condition (diagnostic level)',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	html: '<p>a,b</p>',
	runtimeWarnings: ['state_snapshot_uncloneable', 'state_snapshot_uncloneable']
});
