import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.bind-rest"],
	description: "Binding to a property of an object rest element of the context emits bind_invalid_each_rest",
	kind: 'compile-warning',
	warnings: ["bind_invalid_each_rest"]
});
