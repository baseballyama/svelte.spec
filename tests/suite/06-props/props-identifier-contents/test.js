import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.identifier.contents', 'props.rest.reactive'],
	description: 'A props object declared with a plain identifier has exactly the passed props (including children) and reading it is reactive',
	kind: 'runtime',
	html: '<button>inc</button><p>a,b 1</p><p>a,children y</p><span>child content</span>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>a,b 2</p><p>a,children y</p><span>child content</span>');
	}
});
