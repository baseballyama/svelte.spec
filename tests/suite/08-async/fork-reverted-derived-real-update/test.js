import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.reverted', 'async.fork.speculative'],
	description: 'After fork(() => state++) returns, a synchronous derived of that state read outside the fork has its old value, so a real update of the state made while the fork exists is applied from the old value and selects the matching if branch (ported from the reference sample fork-derived-value; client only: forks do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<button>fork</button><button>update</button>',

	async test({ assert, target, flushSync }) {
		const [fork, update] = target.querySelectorAll('button');

		fork.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>fork</button><button>update</button>');

		update.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>fork</button><button>update</button><p>one</p>');
	}
});
