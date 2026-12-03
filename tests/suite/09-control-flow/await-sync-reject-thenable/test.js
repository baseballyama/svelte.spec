import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.sync-settle', 'await.rejected'],
	description: 'A thenable that calls its rejection callback synchronously from within then renders the catch branch, and the pending branch is not rendered afterwards',
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	html: '<button>show</button>',

	async test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>show</button><output><s>sync error</s></output>');
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>show</button><output><s>sync error</s></output>');
	}
});
