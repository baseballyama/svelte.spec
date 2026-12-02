import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.same-branch', 'if.test-reevaluation'],
	description: 'A test that reads a derived after a short-circuiting operand depends on the derived once the operand no longer short-circuits (svelte test if-block-dependencies)',
	kind: 'runtime',
	html: '<button>first</button><button>second</button><p>first: true, second: false</p>',

	test({ target, assert, flushSync }) {
		const [first, second] = target.querySelectorAll('button');
		second.click();
		flushSync();
		first.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>first</button><button>second</button><p>first: false, second: true</p>');
	}
});
