import { defineTest } from '#harness';

const head = '<button>fork</button><button>toggle</button>';

export default defineTest({
	spec: ['async.fork.reverted', 'async.fork.discard'],
	description: 'A synchronous derived that was evaluated before, whose dependency changed in the real world while nothing read it, and that is evaluated in a discarded fork, has the value computed from the real state when it is next read outside the fork (ported from the reference sample fork-derived-uncached-3; client only: forks do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: head + '<button>clicks: 0</button>',

	async test({ assert, target, flushSync }) {
		const [fork, toggle, increment] = target.querySelectorAll('button');

		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, head + '<button>clicks: 0</button><p>0</p>');
		toggle.click();
		flushSync();

		increment.click();
		flushSync();

		fork.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, head + '<button>clicks: 1</button>');

		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, head + '<button>clicks: 1</button><p>2</p>');
	}
});
