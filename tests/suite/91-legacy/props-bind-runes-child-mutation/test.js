import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.bind-runes-child-mutation'],
	description: 'When a legacy parent binds a prop of a runes-mode child, a mutation of the bound value in the child invalidates the parent binding',
	kind: 'runtime',
	html: '<button>c</button><p>0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '1');
	}
});
