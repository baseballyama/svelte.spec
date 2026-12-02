import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'reactivity.error.effect-boundary'],
	description: 'A derived declared in the script throws when it is re-evaluated for a template expression in a boundary: the boundary handles the exception whether the expression reads only the derived or also other state',
	kind: 'runtime',
	html: '<button>change</button> 0 0 / 0',
	test({ target, flushSync, logs, assert }) {
		const button = target.querySelector('button');
		flushSync(() => button.click());
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>failed alone</p><p>failed with state</p>');
		assert.deepEqual([...logs].sort(), ['caught alone', 'caught with state']);
	}
});
