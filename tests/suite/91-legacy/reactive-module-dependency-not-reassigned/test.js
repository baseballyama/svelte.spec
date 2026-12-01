import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.module-dependency'],
	description: 'A module-script variable that is never reassigned does not cause the warning',
	kind: 'compile',
	warnings: []
});
