import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.warn.referenced-locally-inspect","inspect.no-referenced-locally"],
	description: "Reading props inside $inspect arguments at the top level does not warn state_referenced_locally",
	kind: 'compile',
	warnings: []
});
