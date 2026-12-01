import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.bind-runes-child-mutation'],
	description: 'Near miss: without bind:, a mutation in the runes-mode child does not invalidate the legacy parent',
	kind: 'runtime',
	html: '<button>c</button><p>0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '0');
	}
});
