import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.create', 'svelte-element.tag-change'],
	description: 'In legacy mode, the tag expression may read a store or be a template literal; the element is recreated when its value changes',
	kind: 'runtime',
	html: '<div>store</div><h1>h1</h1><button>change</button>',
	test({ target, flushSync, assert }) {
		const h1 = target.querySelector('h1');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<nav>store</nav><h2>h2</h2><button>change</button>');
		assert.equal(h1.isConnected, false);
	}
});
