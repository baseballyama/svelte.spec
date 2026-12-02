import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.destroyed', 'await.fulfilled', 'await.rejected'],
	description: 'A promise that settles while its block exists renders the then or catch branch; one that settles after the block has been removed renders nothing (svelte test await-pending-destroy)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>new</button><button>remove</button><button>resolve</button><button>reject</button>',

	async test({ target, assert, flushSync, logs }) {
		const [renew, remove, resolve, reject] = target.querySelectorAll('button');
		const settle = async () => {
			for (let i = 0; i < 4; i++) await Promise.resolve();
		};

		renew.click();
		flushSync();
		resolve.click();
		await settle();
		assert.deepEqual(logs, ['await', 'then:ok']);

		logs.length = 0;
		renew.click();
		flushSync();
		reject.click();
		await settle();
		assert.deepEqual(logs, ['await', 'catch:error']);

		logs.length = 0;
		renew.click();
		flushSync();
		remove.click();
		flushSync();
		resolve.click();
		await settle();
		assert.deepEqual(logs, ['await']);

		logs.length = 0;
		renew.click();
		flushSync();
		remove.click();
		flushSync();
		reject.click();
		await settle();
		assert.deepEqual(logs, ['await']);
	}
});
