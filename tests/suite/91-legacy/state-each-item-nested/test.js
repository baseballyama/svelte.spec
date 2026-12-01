import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-enclosing'],
	description: 'Mutating an item of a nested each block also invalidates the bindings of the collection expressions of the enclosing each blocks',
	kind: 'runtime',
	html: '<button>1</button><p>1</p><button>r</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><p>2</p><button>r</button>');
	}
});
