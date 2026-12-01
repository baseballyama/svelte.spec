import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.writes'],
	description: 'A reactive statement may assign any state; this is not a state_unsafe_mutation error',
	kind: 'runtime',
	html: '<p>2 3</p>'
});
