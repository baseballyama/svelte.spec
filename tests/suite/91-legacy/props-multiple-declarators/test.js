import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.declare', 'legacy.props.default'],
	description: 'Each declarator of an export let declaration with several declarators is a prop, with its own default',
	kind: 'runtime',
	html: '<p>1 B C</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>2 B C</p><button>x</button>');
	}
});
