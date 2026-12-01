import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.module-visible"],
	description: "A top-level snippet that could be exported is visible in the module script",
	kind: "runtime",
	html: "<p>function</p>"
});
