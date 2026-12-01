import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.destructure'],
	description: 'An array pattern with a rest element in a let: directive destructures the slot prop (expected failure: the reference client does not declare the binding for the content and throws a ReferenceError)',
	kind: 'runtime',
	html: '2'
});
