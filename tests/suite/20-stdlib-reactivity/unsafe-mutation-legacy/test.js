import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.unsafe-mutation'],
	description: 'In a legacy (non-runes) component, writing a SvelteMap or SvelteSet created outside the reaction while a block effect evaluates the condition of {#if} or the collection of {#each} does not throw, initially and when the block expression is evaluated again',
	kind: 'runtime',
	html: '<p>if ok 2</p><p>each ok 1</p><button>next</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>if ok 3</p><p>each ok 2</p><button>next</button>');
	}
});
