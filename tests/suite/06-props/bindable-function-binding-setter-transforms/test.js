import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.write'],
	description: 'For a function binding, readers observe what the getter returns after the setter call, which is not the assigned value when the setter transforms or ignores it',
	kind: 'runtime',
	html: '<button>OLD</button><button>fixed</button>',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		for (const button of target.querySelectorAll('button')) button.click();
		assert.deepEqual(logs, ['NEW', 'fixed']);
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>NEW</button><button>fixed</button>');
	}
});
