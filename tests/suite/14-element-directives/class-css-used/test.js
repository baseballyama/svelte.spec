import { defineTest } from '#harness';

export default defineTest({
	spec: ["class.css"],
	description: "A class: directive makes the matching class selector used",
	kind: 'compile',
	warnings: []
});
