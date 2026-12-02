import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.pending"],
	description: "$state.eager inside a derived shows the latest value while a batch is pending, so it differs from the plain read until the batch commits (port of runtime-runes/async-state-eager-if; experimental.async, development mode, client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ target, assert, tick }) {
		const [count, shift] = target.querySelectorAll('button');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>0</button><button>shift</button><p>0</p>');
		count.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>shift</button><p>0</p><p>updating</p>');
		count.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>shift</button><p>0</p><p>updating</p>');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>shift</button><p>1</p><p>updating</p>');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>shift</button><p>2</p>');
	}
});
