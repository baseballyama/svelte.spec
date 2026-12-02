import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.pending', 'async.batch.wait'],
	description: 'Comparing a value with its $state.eager counterpart shows whether an update is in progress: the content waiting for the batch sees the old value, the eager value is already the new one',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },

	async test({ assert, target, tick }) {
		const [count, shift] = target.querySelectorAll('button');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>0</button><button>shift</button><p>0</p>');

		count.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>shift</button><p>0</p><p>updating</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>shift</button><p>1</p>');
	}
});
