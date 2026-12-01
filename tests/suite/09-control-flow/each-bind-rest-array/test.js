import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.bind-rest"],
	description: "Binding to an element of an array rest element of the context emits bind_invalid_each_rest",
	kind: 'compile-warning',
	warnings: ["bind_invalid_each_rest"]
});
