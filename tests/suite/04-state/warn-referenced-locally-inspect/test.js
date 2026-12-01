import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally-inspect"],
	description: "Near miss: a reference to a reassigned state variable in the arguments of $inspect(...) is treated as inside a nested function and does not warn",
	kind: 'compile',
	warnings: []
});
