import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.unmarked.declaration-tag"],
	description: "A declaration tag is accepted in an unmarked legacy component",
	kind: 'compile',
	warnings: []
});
