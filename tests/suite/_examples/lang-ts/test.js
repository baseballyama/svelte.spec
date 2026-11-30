import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.typescript'],
	description: 'lang="ts" components and .svelte.ts modules have their types removed',
	kind: 'runtime',
	props: { initial: ['a', 'b'] },
	html: '<button>a</button><button>b</button><p>2 left</p>',

	test({ target, assert, flushSync }) {
		const [a] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a (done)</button><button>b</button><p>1 left</p>');
	}
});
