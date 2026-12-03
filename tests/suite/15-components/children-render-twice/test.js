import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children'],
	description: 'The children snippet may be rendered several times; each rendering reads the state of the parent and stays live',
	kind: 'runtime',
	html: '<button>inc</button><div><span>0</span></div><div><span>0</span></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><div><span>1</span></div><div><span>1</span></div>');
	}
});
