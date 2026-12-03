import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.class-expression'],
	description: 'Inside the body of a class expression named C, C denotes the class even though the instance script declares a (non-reactive) C; outside the class C is the instance binding',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>true 1</p>'
});
