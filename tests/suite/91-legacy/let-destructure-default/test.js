import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.destructure'],
	description: 'An array pattern with default values in a let: directive destructures the slot prop and applies the defaults (proposed expected failure: the reference client declares the bindings in a block that the content cannot see and throws a ReferenceError)',
	kind: 'runtime',
	html: '23'
});
