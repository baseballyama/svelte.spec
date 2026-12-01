import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.valid"],
	description: "TypeScript type arguments and assertions do not change the placement of $state",
	kind: 'compile'
});
