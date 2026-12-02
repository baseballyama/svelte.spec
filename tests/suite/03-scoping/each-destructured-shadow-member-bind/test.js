import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.assign.allowed'],
	description: 'A destructured each context that shadows the collection can be the root of a bound member expression',
	kind: 'runtime',
	html: '<div>b: Hello <input></div><button>x</button>',
	ssrHtml: '<div>b: Hello <input value="Hello"></div><button>x</button>',

	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		input.value = 'Awesome';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>b: Awesome <input></div><button>x</button>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>c: World <input></div><button>x</button>');
		assert.equal(input.value, 'World');
	}
});
