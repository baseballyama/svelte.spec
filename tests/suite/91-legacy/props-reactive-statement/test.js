import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.update', 'legacy.reactive.props'],
	description: 'A reactive statement that depends on a prop runs again when the parent changes the prop',
	kind: 'runtime',
	html: '<p>2</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>4</p><button>x</button>');
	}
});
