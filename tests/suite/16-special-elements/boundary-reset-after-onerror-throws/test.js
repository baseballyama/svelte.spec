import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-after-onerror-throws'],
	description: 'A reset function received by an onerror call that threw recreates the content when it is called later, outside onerror',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0</p><button>inc</button><button>reset</button>',
	test({ target, flushSync, assert }) {
		const [inc, reset] = target.querySelectorAll('button');
		inc.click();
		assert.throws(() => flushSync(), /from onerror/);
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>reset</button>');
		reset.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>2</p><button>inc</button><button>reset</button>');
	}
});
