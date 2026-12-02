import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.new-content', 'async.pending.not-for-updates', 'async.script.suspend'],
	description: 'A branch created by an update that contains a component whose script is suspended at a top-level await is shown, with its static siblings, only when the script has completed; the pending snippet is not shown',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>toggle</button><button>hello</button>',

	async test({ assert, target, tick }) {
		const [toggle, hello] = target.querySelectorAll('button');
		toggle.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>hello</button>');

		hello.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>hello</button><p>condition is true</p><p>hello</p>');
	}
});
