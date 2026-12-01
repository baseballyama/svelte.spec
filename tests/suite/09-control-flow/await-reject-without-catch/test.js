import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.rejected-without-catch'],
	description: 'Without a catch clause, a rejection is reported as an error of the block, which an enclosing error boundary handles',
	kind: 'runtime',
	html: '<button>reject</button><output><i>pending</i></output>',

	async test({ target, assert }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(target.innerHTML, '<button>reject</button><p>failed: oops</p>');
	}
});
