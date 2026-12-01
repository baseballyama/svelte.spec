import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.context-deprecated"],
	description: "context=\"module\" emits no warning in legacy mode",
	kind: 'compile',
	warnings: []
});
