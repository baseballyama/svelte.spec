import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.constant'],
	description:
		'The binding of a let: directive on a component without a slot attribute is not in scope in the start tag of the component: the assignment is to the variable of the script',
	kind: 'compile',
	warnings: []
});
