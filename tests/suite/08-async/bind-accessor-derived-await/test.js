import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.illegal-directive', 'bind.early.await'],
	description: 'await in the argument of a $derived call in the body of an async arrow-function setter is accepted: its root is the argument, not the binding expression',
	kind: 'compile',
	compileOptions: { experimental: { async: true } }
});
