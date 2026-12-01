import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.update-signals', 'legacy.lifecycle.store'],
	description: 'A store subscription is an update signal once it exists: a subscription first read by the template is a dependency of afterUpdate but not of the first run of beforeUpdate',
	kind: 'runtime',
	html: '<p>0 0</p><button>s</button><button>n</button>',
	test({ target, assert, flushSync, logs }) {
		const [s, n] = target.querySelectorAll('button');
		logs.length = 0;
		s.click();
		flushSync();
		assert.deepEqual(logs, ['after']);
		logs.length = 0;
		n.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'after']);
		logs.length = 0;
		s.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'after']);
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>2 1</p>');
	}
});
