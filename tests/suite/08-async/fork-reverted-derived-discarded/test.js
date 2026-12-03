import { defineTest } from '#harness';

const head = '<button>fork</button><button>toggle</button>';

export default defineTest({
	spec: ['async.fork.reverted', 'async.fork.discard'],
	description: 'A synchronous derived first evaluated by content created in a fork that is then discarded (twice) has, outside the fork, the value computed from the real state when that content is later created for real, and follows later real updates (ported from the reference samples fork-derived-uncached-1 and fork-derived-uncached-2; client only: forks do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: head + '<button>clicks: 0</button>',

	async test({ assert, target, flushSync }) {
		const [fork, toggle, increment] = target.querySelectorAll('button');

		fork.click();
		flushSync();
		fork.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, head + '<button>clicks: 0</button>');

		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, head + '<button>clicks: 0</button><p>0</p>');

		increment.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, head + '<button>clicks: 1</button><p>2</p>');
	}
});
