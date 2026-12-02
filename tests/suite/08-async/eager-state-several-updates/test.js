import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.pending', 'async.batch.overlap'],
	description: '$state.eager follows each of several overlapping updates immediately, while the content that awaits shows each intermediate state as the batches settle in order',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [count, shift] = target.querySelectorAll('button');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>0</button><button>shift</button><p>0</p>');

		count.click();
		await tick();
		count.click();
		await tick();
		count.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>3</button><button>shift</button><p>0</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>3</button><button>shift</button><p>1</p>');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>3</button><button>shift</button><p>2</p>');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>3</button><button>shift</button><p>3</p>');
	}
});
