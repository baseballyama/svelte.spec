import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.switch', 'component.props.live'],
	description: 'After a switch, the new instance receives the current values of the same props, keeps following them, and starts with fresh state; switching back creates a new instance again',
	kind: 'runtime',
	html: '<button>rename</button><button>swap</button><button>A x 0</button>',

	test({ target, assert, flushSync }) {
		const [rename, swap] = target.querySelectorAll('button');
		const child = () => target.querySelectorAll('button')[2];
		child().click();
		flushSync();
		assert.equal(child().textContent, 'A x 1');

		rename.click();
		flushSync();
		assert.equal(child().textContent, 'A x! 1');

		swap.click();
		flushSync();
		assert.equal(child().textContent, 'B x! 0');

		rename.click();
		flushSync();
		assert.equal(child().textContent, 'B x!! 0');

		swap.click();
		flushSync();
		assert.equal(child().textContent, 'A x!! 0');
	}
});
