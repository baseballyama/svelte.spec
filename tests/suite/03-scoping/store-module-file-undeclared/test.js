import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.module-file"],
	description: "Near miss: in a module, $name with an undeclared name is a global reference, and runes stay runes",
	kind: 'compile',
	warnings: []
});
