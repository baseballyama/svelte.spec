import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern'],
	description: 'A default value in the context pattern can refer to bindings declared earlier in the same pattern',
	kind: 'runtime',
	html: '<p>[1,2,2][3,4,4]</p>'
});
