import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.instance-experimental"],
	description: "await inside a function of the instance script is not top-level await (near miss)",
	kind: 'compile',
	warnings: []
});
