import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.location'],
	description: '$bindable() as the whole default of a $props() property is accepted, with or without an argument',
	kind: 'compile',
	warnings: []
});
