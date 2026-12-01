import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.template","html.template.no-placement-check"],
	description: "Children of template are exempt",
	kind: "compile",
	warnings: []
});
