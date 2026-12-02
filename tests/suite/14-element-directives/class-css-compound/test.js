import { defineTest } from '#harness';

export default defineTest({
	spec: ['class.css'],
	description: 'A compound selector combining a class of the class attribute and the name of a class: directive is used, as are selectors for each of several directives; a selector for no directive is css_unused_selector',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
