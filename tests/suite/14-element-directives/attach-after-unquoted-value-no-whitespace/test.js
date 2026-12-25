import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.value.block', 'attach.whitespace'],
	description: 'Directly after an unquoted attribute value, {@attach without white space after it is rejected with tag_invalid_placement, not expected_whitespace',
	kind: 'compile-error',
	error: { code: 'tag_invalid_placement' }
});
