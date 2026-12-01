import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.invalid-handler","event.attr.quoted"],
	description: "A quoted value consisting of exactly one expression is an expression value",
	kind: 'compile',
	warnings: []
});
