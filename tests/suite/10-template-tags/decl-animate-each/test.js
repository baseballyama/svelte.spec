import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.placement"],
	description: "A declaration tag next to the only element of a keyed each block does not prevent animate: on that element (ported from validator/animation-each-with-declaration-tag)",
	kind: 'compile',
});
