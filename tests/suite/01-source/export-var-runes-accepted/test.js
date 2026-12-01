import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.instance-var"],
	description: "export var in the instance script of a runes mode component is accepted",
	kind: 'compile',
	warnings: []
});
