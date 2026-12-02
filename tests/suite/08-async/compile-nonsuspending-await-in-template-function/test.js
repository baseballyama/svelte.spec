import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.non-suspending'],
	description: 'An await inside an async function written in the template (an event handler or an immediately invoked arrow function inside an expression) is not suspending, so it needs no option',
	kind: 'compile',
	compileOptions: { experimental: { async: false } },
	warnings: []
});
