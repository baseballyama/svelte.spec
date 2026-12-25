import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.value.block', 'attach.syntax'],
	description: 'An attach tag directly after an unquoted attribute value is part of that value and is rejected',
	kind: 'compile-error',
	error: { code: 'tag_invalid_placement' }
});
