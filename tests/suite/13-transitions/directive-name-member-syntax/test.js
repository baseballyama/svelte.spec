import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.syntax', 'transition.name.member'],
	description: 'Transition directive names may contain member accesses with . and ?.',
	kind: 'compile',
	warnings: []
});
