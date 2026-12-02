import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'A block reactive statement does not implicitly declare anything; it assigns the declared binding (ported from validator/reactive-statement-non-reactive-self-declaration)',
	kind: 'runtime',
	warnings: [],
	html: '<p>p</p>'
});
