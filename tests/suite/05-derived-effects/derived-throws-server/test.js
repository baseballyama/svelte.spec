import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.server.error'],
	description: 'On the server, every read of a derived whose function throws throws the exception of the function (how many times the function is called is implementation-defined on the server)',
	kind: 'ssr',
	html: '<p>boom,boom</p>'
});
