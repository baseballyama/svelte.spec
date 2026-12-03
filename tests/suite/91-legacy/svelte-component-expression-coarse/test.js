import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.render', 'legacy.svelte-component.falsy', 'legacy.template.coarse'],
	description: 'In a marked legacy component, the component expression of svelte:component (a call) is evaluated again when its static dependency changes and not when state it does not read changes (ported from runtime-legacy/dynamic-component-dirty; whether state read only inside the called function is a dependency is implementation-defined, see legacy.template.coarse)',
	kind: 'runtime',
	html: '<button class="i">0</button><button class="p">a</button>',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['get none']);
		target.querySelector('.i').click();
		flushSync();
		assert.deepEqual(logs, ['get none']);
		target.querySelector('.p').click();
		flushSync();
		assert.deepEqual(logs, ['get none', 'get a']);
		assert.htmlEqual(target.innerHTML, '<p>A</p><button class="i">1</button><button class="p">a</button>');
	}
});
