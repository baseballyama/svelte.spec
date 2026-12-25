import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.item.reactive', 'legacy.state.mutation'],
	description: 'Legacy mode: a mutation of an element that is an array updates an each block that takes the element apart with an array pattern, as it does with an object pattern',
	kind: 'runtime',
	html: '<button>mutate</button><p><i>1</i><i>2</i></p><p><i>1</i><i>2</i></p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>mutate</button><p><i>7</i><i>2</i></p><p><i>7</i><i>2</i></p>');
	}
});
