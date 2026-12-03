import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.eval.concatenation'],
	description: 'Expression chunks whose values are not known at compile time are stringified: null and undefined give the empty String, other values their String conversion',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div a="xyz" b="[0|false|1.5]" c="<S>" d="(a,b)"></div>'
});
