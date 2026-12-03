import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.template.coarse'],
	description: 'In a marked legacy component, the this expression of svelte:element (a call) is evaluated again when its static dependency changes and not when other state changes',
	kind: 'runtime',
	html: '<i>x</i><button class="i">0</button><button class="e">e</button>',
	test({ target, assert, flushSync, logs, mode }) {
		assert.deepEqual(logs, ['tag false']);
		target.querySelector('.i').click();
		flushSync();
		assert.deepEqual(logs, ['tag false']);
		target.querySelector('.e').click();
		flushSync();
		assert.deepEqual(logs, ['tag false', 'tag true']);
		assert.htmlEqual(target.innerHTML, '<b>x</b><button class="i">1</button><button class="e">e</button>');
	}
});
