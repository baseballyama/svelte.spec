import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.defaults-tdz'],
	description: 'A default value that reads a name of its own pattern that is not initialized yet throws a ReferenceError on the client in development mode',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>ReferenceError</p><p>ReferenceError</p>'
});
