import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.path-order', 'event.delegate.stop'],
	description: 'Delegated handlers run from the target outwards, also when ancestors have use: actions and non-delegated event attributes; stopPropagation in the target handler stops them (ported from runtime-runes/event-attribute-delegation and event-attribute-delegation-3)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		assert.deepEqual(logs, ['button', 'div 2', 'div 1', 'container']);
		logs.length = 0;
		target.querySelector('input').click();
		flushSync();
		button.click();
		assert.deepEqual(logs, ['button']);
	}
});
