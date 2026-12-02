import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.before-update', 'legacy.lifecycle.after-update', 'legacy.lifecycle.triggers'],
	description: 'Several beforeUpdate and afterUpdate callbacks run in registration order; a change of a prop that the template does not read runs them too (ported from runtime-legacy/lifecycle-render-afterUpdate2)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		b.click();
		flushSync();
		assert.deepEqual(logs, [
			'before', 'before 0, 0', 'after', 'after 0, 0',
			'before', 'before 1, 0', 'after', 'after 1, 0',
			'before', 'before 1, 1', 'after', 'after 1, 1'
		]);
		assert.htmlEqual(target.innerHTML, '<button>a: 1</button><button>b: 1</button><p>a: 1</p>');
	}
});
