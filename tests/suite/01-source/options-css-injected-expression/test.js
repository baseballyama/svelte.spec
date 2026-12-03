import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.css-value"],
	description: "css={\"injected\"} has the static value \"injected\"",
	kind: 'compile',
	warnings: []
});
