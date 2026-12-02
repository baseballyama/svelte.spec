import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.arguments'],
	description: 'Near miss: arguments inside getters, setters and class methods is allowed',
	kind: 'runtime',
	html: '<p>0 2</p>'
});
