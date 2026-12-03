import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.each-item', 'legacy.state.each-item-assign'],
	description: 'Assigning the context binding of an each block whose collection is a prop writes into the array and updates the other expressions of the child that read the prop',
	kind: 'runtime',
	html: '<button>1</button><button>2</button><p>1,2</p>',
	test({ target, assert, flushSync }) {
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>3</button><p>1,3</p>');
	}
});
