import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.unexpected-eof"],
	description: "A string opened with \" and closed with ' runs to the end of the style sheet (ported from the reference test validator/css-mismatched-quotes)",
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
