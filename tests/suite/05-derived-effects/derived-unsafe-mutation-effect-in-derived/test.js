import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.unsafe-mutation.exceptions'],
	description: 'A write performed by an effect function that runs synchronously during the evaluation of a derived ($effect.pre, or the function of $effect.root) is not a write during the derived evaluation and does not throw',
	kind: 'runtime',
	html: '<p>1 5 7</p>',
	ssrHtml: '<p>1 0 0</p>'
});
