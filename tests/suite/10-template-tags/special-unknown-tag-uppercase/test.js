import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.unknown-tag"],
	description: "Tag names are case-sensitive: {@HTML x} is rejected with expected_tag",
	kind: 'compile-error',
	error: { code: 'expected_tag' }
});
