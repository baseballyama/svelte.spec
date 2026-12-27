import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.snapshot.date'],
	description: 'An object with Date.prototype on its prototype chain is taken as a Date, so its getTime method throws, although it has a toJSON method',
	kind: 'runtime',
	html: '<p>TypeError</p>'
});
