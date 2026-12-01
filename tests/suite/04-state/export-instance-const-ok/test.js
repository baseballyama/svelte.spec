import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.instance-script"],
	description: "Near miss: export const of a state variable in the instance script whose properties are changed is accepted",
	kind: 'compile',
	warnings: []
});
