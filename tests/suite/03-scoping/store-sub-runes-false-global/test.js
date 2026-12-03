import { defineTest } from '#harness';

/** The global is set by the instance script on every instantiation and removed again so that it does not leak into later tests. */
function cleanup() {
	delete globalThis.scopingLowerStore;
}

export default defineTest({
	spec: ['store.sub.runes-false'],
	description: 'With runes: false, a subscription to an undeclared lowercase name subscribes to a global',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<p>lower</p>',

	test() {
		cleanup();
	},

	testServer() {
		cleanup();
	}
});
