import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.destructure'],
	description: 'The value of a let: directive may be an object or array literal that destructures the slot prop',
	kind: 'runtime',
	html: '123'
});
