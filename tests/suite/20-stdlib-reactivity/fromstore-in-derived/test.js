import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.reactive'],
	description: 'current read by the template and by a derived follows several writes of the store in one flush (ported from runtime-runes/store-from-state)',
	kind: 'runtime',
	html: '<p>0</p><button>increment</button>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		flushSync(() => {
			button.click();
			button.click();
		});
		assert.htmlEqual(target.innerHTML, '<p>2</p><button>increment</button>');
		flushSync(() => button.click());
		assert.htmlEqual(target.innerHTML, '<p>3</p><button>increment</button><span>exceeded</span>');
	}
});
