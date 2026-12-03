import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.reactive'],
	description: 'current read in a {@const} tag and in the template follows the store (ported from runtime-runes/store-from-state-2)',
	kind: 'runtime',
	html: '<p>0</p><p>0, 0</p><button>increment</button>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		flushSync(() => {
			button.click();
			button.click();
			button.click();
		});
		assert.htmlEqual(target.innerHTML, '<p>3</p><p>3, 6</p><button>increment</button>');
	}
});
