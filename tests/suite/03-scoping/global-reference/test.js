import { defineTest } from '#harness';

/** The global is set by the instance script on every instantiation and removed again so that it does not leak into later tests. */
function cleanup() {
	delete globalThis.__scopingGlobal;
}

export default defineTest({
	spec: ['scope.global', 'scope.expr.evaluation'],
	description: 'Unresolved references read properties of the global object',
	kind: 'runtime',
	html: '<output>global global 2 undefined</output>',

	test() {
		cleanup();
	},

	testServer() {
		cleanup();
	}
});
