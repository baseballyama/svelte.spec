import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.update-order', 'reactivity.effect.destroyed-not-run'],
	description: 'When one handler changes a property and then removes the object that an {#if} guards, the branch is removed without its template effects reading the removed object (ported from the svelte sample if-dependency-order)',
	kind: 'runtime',
	html: '<button>Click</button><p>expires in 1 click</p>',
	test({ target, assert, flushSync }) {
		flushSync(() => target.querySelector('button').click());
		assert.htmlEqual(target.innerHTML, '');
	}
});
