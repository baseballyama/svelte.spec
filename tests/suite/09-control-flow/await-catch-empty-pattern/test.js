import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.pattern"],
	description: "In a {:catch} tag, white space before } is followed by a required pattern: expected_pattern",
	kind: 'compile-error',
	error: { code: 'expected_pattern' }
});
