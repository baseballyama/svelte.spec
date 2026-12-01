import { defineTest } from '#harness';

export default defineTest({
	spec: ["inspect.no-referenced-locally"],
	description: "Reading a reassigned state variable inside $inspect arguments at the top level does not warn",
	kind: 'compile',
	warnings: []
});
