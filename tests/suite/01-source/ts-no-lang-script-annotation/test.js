import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values"],
	description: "A type annotation in a script without lang is a syntax error when [TS] is false",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
