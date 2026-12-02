import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.initial', 'key.same', 'key.change', 'key.server'],
	description: 'After hydration, the hydrated content of a key block is updated in place while the key is unchanged and replaced when the key changes (svelte test key-block-post-hydrate)',
	kind: 'runtime',
	html: '<button>other</button><button>key</button><p><span>1:0</span></p>',

	test({ target, assert, flushSync }) {
		const [other, key] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const span = p.querySelector('span');

		other.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>1:1</span>');
		assert.equal(p.querySelector('span'), span);

		key.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>2:1</span>');
		assert.notEqual(p.querySelector('span'), span);
		assert.equal(p.querySelectorAll('span').length, 1);
	}
});
