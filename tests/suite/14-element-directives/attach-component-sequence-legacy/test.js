import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.sequence"],
	description: "In legacy mode too, an unparenthesized sequence expression in an attach tag on a component is attribute_invalid_sequence_expression",
	kind: 'compile-error',
	error: { code: 'attribute_invalid_sequence_expression' }
});
