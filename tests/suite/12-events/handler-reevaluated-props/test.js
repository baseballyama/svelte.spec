import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated'],
	description: 'A handler expression that is a prop, a prop with a default value, or a $derived is read at each dispatch: after the parent replaces the function, the new function is called',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		const [prop, derived, change] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		prop.click();
		derived.click();
		p.dispatchEvent(new window.Event('ping'));
		change.click();
		flushSync();
		prop.click();
		derived.click();
		p.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['first', 'first', 'default', 'second', 'second', 'ping']);
	}
});
