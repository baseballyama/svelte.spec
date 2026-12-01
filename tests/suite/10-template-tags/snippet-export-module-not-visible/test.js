import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.module-visible"],
	description: "A snippet that cannot be exported is not visible in the module script: the reference resolves to a global",
	kind: "runtime",
	html: "<p>undefined</p>"
});
