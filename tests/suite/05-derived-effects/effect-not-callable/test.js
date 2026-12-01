import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.not-callable'],
	description: 'A $effect call whose argument is not callable succeeds; running the effect throws a TypeError, which reaches the enclosing error boundary (a boundary is used so that the error does not leave an unfinished flush behind)',
	kind: 'runtime',
	html: '<p>failed</p>',
	ssrHtml: '<p>child</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['after $effect(5)', true]);
	}
});
