import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.spread'],
	description: 'A spread of a plain (non-reactive) object is not tracked: mutating the object does not update the child',
	kind: 'runtime',
	html: '<button>change 0</button><p>[a=number:1]</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change 1</button><p>[a=number:1]</p>');
	}
});
