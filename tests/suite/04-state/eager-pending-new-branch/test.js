import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.pending"],
	description: "A $state.eager read in a branch created while a batch is pending sees the latest value, a plain read sees the committed one (port of runtime-runes/async-state-eager-not-connected; experimental.async, client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		const buttons = '<button>count</button><button>eager</button><button>plain</button><button>shift</button>';
		await tick();
		const [count, eager, plain, shift] = target.querySelectorAll('button');
		count.click();
		await tick();
		assert.htmlEqual(target.innerHTML, buttons + '<p>0</p>');
		eager.click();
		await tick();
		assert.htmlEqual(target.innerHTML, buttons + '<p>0</p><span>1</span>');
		plain.click();
		await tick();
		assert.htmlEqual(target.innerHTML, buttons + '<p>0</p><span>1</span><b>0</b>');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, buttons + '<p>1</p><span>1</span><b>1</b>');
	}
});
