import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.latest', 'await.rejected-without-catch'],
	description: 'A rejection of a promise that has been replaced is ignored: it is not reported even though the block has no catch clause',
	kind: 'runtime',
	html: '<button>replace</button><button>reject first</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync }) {
		const [replace, reject] = target.querySelectorAll('button');
		replace.click();
		flushSync();
		reject.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(target.innerHTML, '<button>replace</button><button>reject first</button><output><i>pending</i></output>');
	}
});
