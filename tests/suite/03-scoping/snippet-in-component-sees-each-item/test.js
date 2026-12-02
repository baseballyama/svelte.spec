import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.snippet', 'scope.fragment'],
	description: 'A snippet declared inside a component in an each block sees the each context, initially and after the collection changes',
	kind: 'runtime',
	html: '<p>a</p><a href="#">a</a><p>b</p><a href="#">b</a><button>x</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>c</p><a href="#">c</a><button>x</button>');
	}
});
