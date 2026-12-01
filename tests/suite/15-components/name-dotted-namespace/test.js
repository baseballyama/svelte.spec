import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.dotted', 'component.name.evaluation'],
	description: 'A dotted component name is evaluated as a member expression, at any depth, even if it starts with a lowercase letter',
	kind: 'runtime',
	html: '<p>a</p><p>b</p>'
});
