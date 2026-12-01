import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.returns'],
	description: 'untrack(fn) calls fn once and returns its result',
	kind: 'runtime',
	html: '<p>42 undefined</p>'
});
