import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.placement"],
	description: "Const tags are accepted directly inside every allowed parent (svelte:component only emits its deprecation warning)",
	kind: "compile",
	warnings: ["svelte_component_deprecated"]
});
