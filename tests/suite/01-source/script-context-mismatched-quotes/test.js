import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.value-quotes","source.script.context-value"],
	description: "A static attribute value that begins with a quote loses its first and last code points even when the quotes do not match: context=\"module' is the value module",
	kind: "compile",
	warnings: [],
});
