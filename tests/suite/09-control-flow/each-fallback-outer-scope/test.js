import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.scope', 'each.fallback'],
	description: 'The else fragment of an each block refers to the bindings of the enclosing scope, not the context, including for assignments (svelte test each-fallback-outer-scope)',
	kind: 'runtime',
	html: '<button>outer</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>changed</button>');
	}
});
