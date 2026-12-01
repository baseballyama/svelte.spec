import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag", "html.autoclose.warning-start"],
	description: "optgroup is closed by an optgroup start tag (top level, so no placement check applies; otherwise the first optgroup would be left open)",
	kind: 'compile-warning',
	warnings: ["element_implicitly_closed"]
});
