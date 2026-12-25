import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local', 'bindable.unbound.local', 'props.reassign.update-expression'],
	description: 'An update expression on a prop evaluates as in ECMAScript: a string is converted to a number and a BigInt is changed by 1n (expected failure on the client: the reference adds the number 1 to the value as it is, which concatenates strings and throws a TypeError for a BigInt)',
	kind: 'runtime',
	html: '<p>bigint 5, bigint 6, bigint 5, number 7, number 8, number 9, number 6, bigint 5, bigint 6</p>'
});
