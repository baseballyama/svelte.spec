import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.warning.component-name-lowercase"],
	description: "A regular element named like an unused import warns",
	kind: "compile-warning",
	warnings: ["component_name_lowercase"]
});
