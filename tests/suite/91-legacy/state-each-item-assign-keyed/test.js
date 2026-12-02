import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'Assigning the context binding of a keyed each block writes the new value into the collection and updates the template',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p>a,b</p>',
	test({ target, assert, flushSync }) {
		const [, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b!</button><p>a,b!</p>');
	}
});
