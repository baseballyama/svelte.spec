import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.whitespace"],
	description: "An attach tag without white space after @attach is expected_whitespace",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
