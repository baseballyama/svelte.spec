import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.reactive', 'lib.reactivity.subscriber.stop', 'lib.reactivity.subscriber.resubscribe-derived'],
	description: 'A template expression that stops reading current while another state hides it, and reads it again after the store changed in the same handler, shows the new value, directly and through a derived (ported from runtime-runes/store-inside-derived)',
	kind: 'runtime',
	html: '<p>0</p><p>0</p><p>0</p><button>loading</button><button>increment</button>',

	async test({ target, assert, flushSync }) {
		const [loading, increment] = target.querySelectorAll('button');
		loading.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>loading</p><p>loading</p><p>loading</p><button>loading</button><button>increment</button>');
		increment.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><p>1</p><p>1</p><button>loading</button><button>increment</button>');
		loading.click();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		increment.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>2</p><p>2</p><p>2</p><button>loading</button><button>increment</button>');
	}
});
