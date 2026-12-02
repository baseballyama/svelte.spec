import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'Assignments made while the instance script runs (inside initializers and loop heads) give the initial values rendered by the template',
	kind: 'runtime',
	html: '<p>2 2 3 2</p>'
});
