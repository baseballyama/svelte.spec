import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler', 'event.component.prop'],
	description: 'Attributes of components that start with on may have text values or no value',
	kind: 'compile',
	warnings: []
});
