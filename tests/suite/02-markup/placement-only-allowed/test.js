import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Children listed in an only entry are accepted",
	kind: 'compile',
	warnings: []
});
