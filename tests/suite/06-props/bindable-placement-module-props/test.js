import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement', 'bindable.early.location'],
	description: 'In a Svelte module, the $props() call that contains $bindable is what is misplaced',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
