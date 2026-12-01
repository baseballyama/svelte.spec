import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.text-placement"],
	description: "Text inside a component inside table is not checked against the table",
	kind: "compile",
	warnings: []
});
