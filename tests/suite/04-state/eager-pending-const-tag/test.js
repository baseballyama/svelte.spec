import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.pending", "state.eager.anywhere"],
	description: "$state.eager in a {@const} tag sees the new value while the batch is pending (port of runtime-runes/async-state-eager-const; experimental.async, development mode, client only)",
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
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>shift</button><p>0 (...)</p>');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>shift</button><p>1</p>');
	}
});
