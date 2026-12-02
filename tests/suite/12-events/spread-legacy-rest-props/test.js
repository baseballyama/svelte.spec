import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.handler', 'event.spread.update', 'event.component.forward'],
	description: 'Legacy mode: on-prefixed properties of $$restProps and of a spread object are event handlers; when the parent passes a new function, the new one is called',
	kind: 'runtime',
	compileOptions: { runes: false },
	test({ target, assert, logs, flushSync, window }) {
		const [child] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		child.click();
		p.dispatchEvent(new window.Event('ping'));
		p.click();
		target.querySelector('.swap').click();
		flushSync();
		child.click();
		assert.deepEqual(logs, ['first', 'ping', 'capture', 'second']);
		assert.equal(p.attributes.length, 0);
	}
});
