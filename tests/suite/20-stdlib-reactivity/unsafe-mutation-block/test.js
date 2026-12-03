import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.unsafe-mutation'],
	description: 'In a runes component, writing a SvelteMap or SvelteSet created outside the reaction while a block effect evaluates the condition of {#if} or the collection of {#each} (member accesses that reach a getter, so no derived memoizes them) throws and leaves the instance unchanged, initially and when the block expression is evaluated again (client only: the server variant has no reactions, so the writes succeed there)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>if threw</p><p>each threw</p><button>next</button><output>1 0</output>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>if threw</p><p>each threw</p><button>next</button><output>1 0</output>');
	}
});
