import { defineTest } from '#harness';

export default defineTest({
	spec: ["class.css"],
	description: "A class: directive does not make a class selector with another name used",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
