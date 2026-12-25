import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.snippet-conflict'],
	description: 'A reference to a snippet parameter named $$slots does not conflict with a render tag',
	kind: 'compile'
});
