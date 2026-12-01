import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.declarations'],
	description: 'Method, static method and constructor overload signatures are removed',
	kind: 'runtime',
	html: '<p>v m s</p>'
});
