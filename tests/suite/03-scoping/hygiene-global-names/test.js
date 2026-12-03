import { defineTest } from '#harness';

const NAMES = ['frag', 'root', 'anchor', 'node', 'text', 'fragment', 'template'];

/** The globals are set by the instance script on every instantiation and removed again so that they do not leak into later tests. */
function cleanup() {
	for (const name of NAMES) delete globalThis[name];
}

export default defineTest({
	spec: ['scope.hygiene-globals'],
	description: 'A global reference whose name the implementation might use internally still denotes the global',
	kind: 'runtime',
	html: '<p>frantgp</p><p><span>f</span></p>',

	test() {
		cleanup();
	},

	testServer() {
		cleanup();
	}
});
