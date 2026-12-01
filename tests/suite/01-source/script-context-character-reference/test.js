import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.context-value", "source.script.static-attributes"],
	description: "Character references in static attribute values are decoded: context=\"&#109;odule\" is context=\"module\"",
	kind: 'compile',
	warnings: []
});
