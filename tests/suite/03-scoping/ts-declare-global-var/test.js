import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.namespace","ts.erase.declarations"],
	description: "The body of declare global is ambient and erased even when it declares a variable",
	kind: 'compile'
});
