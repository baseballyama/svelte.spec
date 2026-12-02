import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'An update expression on the context binding of an each block with an index writes the element at that index',
	kind: 'runtime',
	html: '<button>0:1</button><button>1:2</button><button>2:3</button><p>1,2,3</p>',
	test({ target, assert, flushSync }) {
		const buttons = target.querySelectorAll('button');
		buttons[2].click();
		buttons[2].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0:1</button><button>1:2</button><button>2:5</button><p>1,2,5</p>');
	}
});
