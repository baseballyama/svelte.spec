import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.comment"],
	description: "A <script lang=\"ts\"> start tag inside an HTML comment does not enable TypeScript",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
