import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.tostore.update'],
	description: 'When the component that subscribed a toStore store with $name is destroyed because the state that get reads became undefined, get is not run again after the unsubscription (no error is thrown) (ported from runtime-runes/toStore-teardown)',
	kind: 'runtime',
	html: '<button>set</button><button>clear</button><p>hello</p>',

	test({ target, assert, flushSync }) {
		const [set, clear] = target.querySelectorAll('button');
		set.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button><button>clear</button><p>world</p>');
		clear.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button><button>clear</button>');
		set.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button><button>clear</button><p>world</p>');
	}
});
