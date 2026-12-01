import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item'],
	description: 'Mutating an each block item invalidates the variables of the collection expression',
	kind: 'runtime',
	html: '<button>1</button><button>2</button><p>3</p>',
	test({ target, assert, flushSync }) {
		const [a] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>2</button><p>4</p>');
	}
});
