import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.forward-reference-runes'],
	description:
		'In development mode, an initializer that reads a name that the pattern of a later const tag declares throws a ReferenceError, also if the enclosing scope declares the same name (client only: without transformError, the server render throws the error)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>ReferenceError</p>'
});
