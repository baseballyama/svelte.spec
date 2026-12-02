import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.component'],
	description: 'Each component instance in an each block has its own component event listener (ported from runtime-legacy/component-events-each)',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const buttons = target.querySelectorAll('button');
		buttons[0].click();
		buttons[2].click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'a,c');
	}
});
