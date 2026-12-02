import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.value', 'store.sub.update', 'scope.top-level-snippet'],
	description: 'A store may hold a top-level snippet, which the instance script can reference; {@render $snippet()} renders the current value',
	kind: 'runtime',
	html: '<p>hello world</p><button>x</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>bye</p><button>x</button>');
	}
});
