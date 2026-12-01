import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'Assigning a binding of a destructured each context writes the corresponding property of the element',
	kind: 'runtime',
	html: '<button>1</button><button>2</button><p>1,2</p>',
	test({ target, assert, flushSync }) {
		target.querySelectorAll('button')[0].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>10</button><button>2</button><p>10,2</p>');
	}
});
