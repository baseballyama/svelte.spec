import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.render'],
	description: 'Instances created by svelte:self receive prop updates: the recursion grows and shrinks when the props change',
	kind: 'runtime',
	html: '<span>0</span><span>1</span><button class="more">more</button><button class="less">less</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('.more').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<span>0</span><span>1</span><span>2</span><button class="more">more</button><button class="less">less</button>');
		target.querySelector('.less').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<span>0</span><button class="more">more</button><button class="less">less</button>');
	}
});
