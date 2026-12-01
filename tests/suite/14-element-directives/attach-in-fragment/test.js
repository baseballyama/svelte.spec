import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.fragment"],
	description: "An attach tag as a node of a fragment is expected_tag",
	kind: 'compile-error',
	error: { code: 'expected_tag' }
});
