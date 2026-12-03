import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.context-value","source.static-attribute.value-quotes"],
	description: "context=module (unquoted) is a module script: two scripts with different contexts are accepted",
	kind: 'compile',
	warnings: []
});
