import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.namespace-value"],
	description: "namespace={\"svg\"} is a static value",
	kind: 'compile',
	warnings: []
});
