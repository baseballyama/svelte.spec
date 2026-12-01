import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.pending"],
	description: "While a batch waits for an await expression, $state.eager shows the new value and plain reads keep the old one (experimental.async; client only: the server renders each await once and has no pending batches)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		const [increment, shift] = target.querySelectorAll('button');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>0</button><button>shift</button><p>0 0</p>');

		increment.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>shift</button><p>0 0</p>');

		increment.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>shift</button><p>0 0</p>');

		shift.click();
		await tick();
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>shift</button><p>2 2</p>');
	}
});
