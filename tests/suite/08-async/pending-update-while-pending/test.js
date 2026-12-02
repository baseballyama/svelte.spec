import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.initial'],
	description: 'When the content of a boundary that shows its pending snippet is updated before its initial work settles, the pending snippet stays until the work of the update has settled too',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>shift</button><button>increment</button> loading',

	async test({ assert, target, tick }) {
		await tick();
		const [shift, increment] = target.querySelectorAll('button');
		increment.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>increment</button> loading');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>increment</button> loading');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>increment</button> 1');
	}
});
