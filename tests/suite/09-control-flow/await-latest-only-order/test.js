import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.latest'],
	description: 'When the latest promise settles first and an earlier promise settles afterwards, the value of the latest promise stays',
	kind: 'runtime',
	html: '<button>new</button><button>second</button><button>first</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync }) {
		const [renew, second, first] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		renew.click();
		flushSync();
		second.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>second</b>');
		first.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>second</b>');
	}
});
