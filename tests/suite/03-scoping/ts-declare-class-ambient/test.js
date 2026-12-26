import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.declarations', 'ts.invalid.accessor', 'ts.invalid.decorator'],
	description: 'A declare class is ambient and erased whatever it contains: an accessor field and a decorator in it are no early errors, also with export',
	kind: 'runtime',
	html: '<p>undefined undefined</p>'
});
