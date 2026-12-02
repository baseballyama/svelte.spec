import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated'],
	description: 'Legacy mode: a handler expression that is an exported prop (with or without a default value) is read at each dispatch, so the function passed by the parent after an update is called',
	kind: 'runtime',
	compileOptions: { runes: false },
	test({ target, assert, logs, flushSync, window }) {
		const [child] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		child.click();
		p.dispatchEvent(new window.Event('ping'));
		target.querySelector('.change').click();
		flushSync();
		child.click();
		p.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['first', 'default', 'second', 'ping']);
	}
});
