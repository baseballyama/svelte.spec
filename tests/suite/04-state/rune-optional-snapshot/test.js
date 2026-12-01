import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.optional-call", "state.placement.optional-call"],
	description: "An optional call $state.snapshot?.(o) is a rune call of $state.snapshot: it returns a snapshot of o",
	kind: 'runtime',
	html: '<p>1 2</p>'
});
