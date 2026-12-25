import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.before-use', 'decl.derived', 'svelte-head.title.client'],
	description: 'A svelte:head that precedes a declaration tag sees the value of a derived that the tag declares, and follows its changes',
	kind: 'runtime',
	html: '<button>2</button>',

	test({ target, window, assert, flushSync }) {
		assert.equal(window.document.title, '2 doubled');

		target.querySelector('button').click();
		flushSync();
		assert.equal(window.document.title, '4 doubled');
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
	}
});
