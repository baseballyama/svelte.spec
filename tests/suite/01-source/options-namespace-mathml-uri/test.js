import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.namespace-uri", "options.element.namespace-value"],
	description: "The MathML namespace URI is accepted",
	kind: 'compile',
	warnings: []
});
