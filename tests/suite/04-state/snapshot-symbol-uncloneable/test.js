import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.uncloneable", "state.snapshot.warning"],
	description: "A symbol and a function inside a snapshot are kept as is, and exactly one state_snapshot_uncloneable warning is emitted (development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>true 1 function false</p>',
	runtimeWarnings: ['state_snapshot_uncloneable']
});
