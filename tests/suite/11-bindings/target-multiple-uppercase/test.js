import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.attribute-names', 'bind.target.select-multiple'],
	description: 'A dynamic attribute named MULTIPLE is not the multiple attribute for the target rules, so attribute_invalid_multiple is not reported',
	kind: 'compile',
	warnings: []
});
