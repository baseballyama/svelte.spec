import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props', 'legacy.props.rest-props'],
	description: '$$props and $$restProps contain the props passed through a spread, including keys added by a later update',
	kind: 'runtime',
	html: '<p>1 a,b b</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>3 a,b,c b,c</p><button>x</button>');
	}
});
