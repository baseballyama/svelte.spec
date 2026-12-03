import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.lang-attribute"],
	description: "lang=\"ts\" after a quoted generics attribute that contains \">\" makes [TS] true",
	kind: 'compile',
	warnings: []
});
