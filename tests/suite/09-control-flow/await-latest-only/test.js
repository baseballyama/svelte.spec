import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.latest'],
	description: 'Only the settlement of the most recent value of the expression is used; an earlier promise that settles later is ignored',
	kind: 'runtime',
	html: '<button>new</button><button>first</button><button>second</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync }) {
		const [next, first, second] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		next.click();
		flushSync();
		first.click();
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');
		second.click();
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(output.innerHTML, '<b>second</b>');
	}
});
