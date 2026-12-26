import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.expressions', 'ts.lang'],
	description: 'Near miss of ts-for-head-wrapped-target: the object of a member target in the head of for-of is wrapped, and the target is in parentheses',
	kind: 'runtime',
	html: '<p>12</p>'
});
