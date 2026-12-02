import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.transparent'],
	description: 'A traced effect that reads state holding null works as without $inspect.trace (adapted from runtime-runes/inspect-trace-null; no server mode: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<button>null</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
