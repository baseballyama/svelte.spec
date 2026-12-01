import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.contents', 'props.rest.reactive'],
	description: 'The rest props object has exactly the passed props that are not named in the pattern, and reading it is reactive',
	kind: 'runtime',
	html: '<button>inc</button><p>e,f | false false false true | 1 </p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>e,f | false false false true | 2 </p>');
	}
});
