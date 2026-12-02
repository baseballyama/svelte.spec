import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call'],
	description: 'In legacy mode, a function parameter of an action in an each block with a destructured context closes over the values of its own item',
	kind: 'runtime',
	html: '<button>0: foo</button><button>1: bar</button><button>2: baz</button><p>first: </p><p>second: </p>',
	test({ target, assert, flushSync }) {
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0: foo</button><button>1: bar</button><button>2: baz</button><p>first: 1</p><p>second: bar</p>');
	}
});
