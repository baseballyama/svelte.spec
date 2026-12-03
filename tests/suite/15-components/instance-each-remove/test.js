import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.instance.destroy'],
	description: 'Removing one item of a keyed each block destroys only the instance of that item; the other instances keep their state',
	kind: 'runtime',
	html: '<p><button>remove</button></p><button>1:0</button><button>2:0</button><button>3:0</button>',

	test({ target, assert, flushSync, logs }) {
		const [remove, a, , c] = target.querySelectorAll('button');
		a.click();
		c.click();
		c.click();
		flushSync();
		remove.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p><button>remove</button></p><button>1:1</button><button>3:2</button>');
		assert.deepEqual(logs, ['destroy 2']);
	}
});
