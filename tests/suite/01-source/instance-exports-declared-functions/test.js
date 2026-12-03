import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.instance-export-functions'],
	description: 'Exported function declarations and exported const functions are properties of the instance exports object',
	kind: 'runtime',
	html: '<p>clicks: 0</p><button>Increment</button><button>Decrement</button><button>Double</button>',

	test({ target, assert, flushSync }) {
		const [inc, dec, dbl] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		inc.click();
		flushSync();
		dbl.click();
		flushSync();
		assert.equal(p.textContent, 'clicks: 2');
		dec.click();
		flushSync();
		assert.equal(p.textContent, 'clicks: 1');
	}
});
