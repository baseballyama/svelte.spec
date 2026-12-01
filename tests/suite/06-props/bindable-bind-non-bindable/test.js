import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.not-bindable'],
	description: 'bind: on a prop not declared with $bindable() is not an error; the value flows only from parent to child',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>a</button><p>a</p><button>parent</button>',

	test({ target, assert, flushSync }) {
		const [child, parent] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>child</button><p>a</p><button>parent</button>');
		parent.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>b</button><p>b</p><button>parent</button>');
	}
});
