import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'Assigning legacy state from a handler inside each and if blocks updates the template',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p></p>',
	test({ target, assert, flushSync }) {
		const [, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'b');
	}
});
