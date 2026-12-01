import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content'],
	description: 'A content-editable binding suppresses the warning',
	kind: 'compile',
	warnings: []
});
