import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.returns'],
	description: 'untrack(fn) calls fn exactly once, with no arguments, and returns its result',
	kind: 'runtime',
	html: '<p>42 undefined 1 0</p>'
});
