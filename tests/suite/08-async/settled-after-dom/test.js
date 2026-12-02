import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.settled.resolves'],
	description: 'settled() called from outside a component (the test) right after a change resolves after the DOM shows the change (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const { settled } = await import('svelte');
		const [shift, update] = target.querySelectorAll('button');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>update</button><p>hello</p>');

		update.click();
		const promise = settled();
		await tick();
		shift.click();
		await promise;
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>update</button><p>goodbye</p>');
	}
});
