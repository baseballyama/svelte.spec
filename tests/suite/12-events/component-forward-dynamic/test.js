import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.component.forward', 'event.spread.update'],
	description: 'A handler forwarded through rest props is replaced when the parent passes another function, and removed when the parent passes undefined',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		const [button] = target.querySelectorAll('button');
		const fire = () => {
			button.click();
			button.dispatchEvent(new window.Event('ping'));
		};
		fire();
		target.querySelector('.change').click();
		flushSync();
		fire();
		assert.deepEqual(logs, ['first', 'ping first', 'second']);
	}
});
