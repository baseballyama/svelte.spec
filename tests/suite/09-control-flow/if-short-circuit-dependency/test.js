import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.test-reevaluation', 'if.select'],
	description: 'A state read only after the short-circuiting part of a test becomes a dependency once it is read: changing it then reselects the branch',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p>shown</p>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><p>hidden</p>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><p>shown</p>');
	}
});
