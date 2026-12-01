import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.declarations"],
	description: "A namespace with a dotted name that contains only type declarations is erased",
	kind: 'compile'
});
