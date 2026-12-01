import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.text-placement"],
	description: "White-space-only text inside table is allowed",
	kind: "compile",
	warnings: []
});
