import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.const-binding', 'derived.override.binding'],
	description: 'A bind: directive whose expression is a derived variable declared with let, including one bound by a destructuring pattern, is accepted',
	kind: 'compile',
	warnings: []
});
