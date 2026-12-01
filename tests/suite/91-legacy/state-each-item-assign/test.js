import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'Assigning the context binding of an each block writes the element of the collection and invalidates the collection',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p>a,b</p>',
	test({ target, assert, flushSync }) {
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b!</button><p>a,b!</p>');
	}
});
