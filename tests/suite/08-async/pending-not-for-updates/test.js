import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.initial', 'async.pending.not-for-updates'],
	description: 'The pending snippet is shown while the content is first created; later updates keep the current content until the new work resolves',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>increment</button><button>shift</button><p>loading</p>',

	async test({ assert, target, tick }) {
		const [increment, shift] = target.querySelectorAll('button');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><button>shift</button><p>0</p>');

		increment.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><button>shift</button><p>0</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><button>shift</button><p>1</p>');
	}
});
