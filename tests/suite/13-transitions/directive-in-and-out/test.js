import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.duplicate', 'transition.conflict'],
	description: 'An element may have one in: and one out: directive (near miss of transition_duplicate and transition_conflict)',
	kind: 'compile',
	warnings: []
});
