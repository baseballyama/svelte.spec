import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.decorator"],
	description: "Member decorators are rejected",
	kind: 'compile-error',
	error: {code: "typescript_invalid_feature"}
});
