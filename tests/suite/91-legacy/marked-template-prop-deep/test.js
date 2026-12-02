import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.template.coarse', 'legacy.props.object-change'],
	description: 'A call in the template of a marked legacy component that reads a prop is updated when the parent invalidates the prop object (ported from runtime-legacy/reactive-value-coerce)',
	kind: 'runtime',
	html: '1-1 <button>go</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '2-2 <button>go</button>');
	}
});
