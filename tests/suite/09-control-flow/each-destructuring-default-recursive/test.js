import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern'],
	description: 'A function in a default value of the context pattern can call itself through the identifier that it is the default value of',
	kind: 'runtime',
	html: '<p>3</p>'
});
