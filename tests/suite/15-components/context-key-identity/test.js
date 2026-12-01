import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.key'],
	description: 'Context keys may be any value and are compared with SameValueZero: objects by identity, 1 and "1" are different keys, NaN matches NaN',
	kind: 'runtime',
	html: '<p>object  number  nan</p>'
});
