import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.statement-kinds'],
	description: 'Declarations inside the block of a reactive statement are local to the block and may shadow top-level bindings (ported from validator/valid-reactive-vars)',
	kind: 'runtime',
	html: '<h1>Hello cdd cc d</h1>'
});
