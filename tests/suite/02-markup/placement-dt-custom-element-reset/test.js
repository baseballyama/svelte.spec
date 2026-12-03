import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.placement.custom-elements', 'html.placement.ancestor'],
	description: 'A custom element between a dd and a nested dt or dd stops the reset search of IsValidDescendant, so no error is reported',
	kind: 'compile',
	warnings: []
});
