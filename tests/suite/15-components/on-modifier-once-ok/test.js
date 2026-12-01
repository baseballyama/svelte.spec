import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.on.modifiers', 'component.directive.invalid'],
	description: 'Near miss (legacy mode): on: with the once modifier and let: directives are allowed on components',
	kind: 'compile',
	warnings: []
});
