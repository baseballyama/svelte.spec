import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description: 'A component inside a block may render nothing, so the element before the block is a possible sibling of the element after it',
	kind: 'compile',
	warnings: []
});
