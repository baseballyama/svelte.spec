import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.css"],
	description: "A style: directive makes a scoped [style] attribute selector used",
	kind: 'compile',
	warnings: []
});
