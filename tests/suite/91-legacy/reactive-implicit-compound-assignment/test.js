import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'A compound or logical assignment to an undeclared identifier in a reactive statement declares it: x starts undefined, so x += 1 gives NaN, and y ??= 5 gives 5 (client and hydrate fail on the reference, sec-annex-f-implicit-compound)',
	kind: 'runtime',
	html: '<p>NaN 5</p>'
});
