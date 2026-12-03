import { defineTest } from '#harness';

/** The global is set by the instance script on every instantiation and removed again so that it does not leak into later tests. */
function cleanup() {
	delete globalThis.ScopingGlobalStore;
}

export default defineTest({
	spec: ['store.sub.global'],
	description: 'A store subscription whose store name is undeclared and starts with an uppercase letter subscribes to a global',
	kind: 'runtime',
	html: '<p>global</p>',

	test() {
		cleanup();
	},

	testServer() {
		cleanup();
	}
});
