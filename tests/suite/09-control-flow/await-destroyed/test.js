import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.destroyed'],
	description: 'Settlements observed after the block has been destroyed are ignored: nothing is rendered and a rejection without a catch clause is not reported',
	kind: 'runtime',
	html: '<button>hide</button><button>settle</button><i>p</i><i>p</i>',

	async test({ target, assert, flushSync, logs }) {
		const [hide, settle] = target.querySelectorAll('button');
		await new Promise((r) => setTimeout(r, 0));
		hide.click();
		flushSync();
		settle.click();
		await new Promise((r) => setTimeout(r, 10));
		assert.deepEqual(logs, []);
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>settle</button>');
	}
});
