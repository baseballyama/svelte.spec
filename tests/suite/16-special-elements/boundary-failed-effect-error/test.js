import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed-effect-error'],
	description: 'An error thrown by an effect of the failed snippet after it was created is handled by the same boundary, which renders its failed snippet anew',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<span>0</span><button>+</button>',
	test({ target, flushSync, assert, logs }) {
		let button = target.querySelector('button');
		button.click();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['caught too high']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><span>0</span><button>+</button>');

		button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>failed</p><span>1</span><button>+</button>');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['caught too high', 'caught too high']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><span>0</span><button>+</button>');
	}
});
