import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.instance-export-functions'],
	description: 'Functions and const bindings exported with (renaming) export specifiers are properties of the instance exports object; calling them updates the instance',
	kind: 'runtime',
	html: '<p>clicks: 0</p><button>Increment</button><button>Decrement</button><button>Double</button>',

	test({ target, assert, flushSync }) {
		const [inc, dec, dbl] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		inc.click();
		flushSync();
		assert.equal(p.textContent, 'clicks: 1');
		dbl.click();
		flushSync();
		assert.equal(p.textContent, 'clicks: 2');
		inc.click();
		flushSync();
		assert.equal(p.textContent, 'clicks: 3');
		dec.click();
		flushSync();
		assert.equal(p.textContent, 'clicks: 2');
	}
});
