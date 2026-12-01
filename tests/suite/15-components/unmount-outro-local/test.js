import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.unmount.outro'],
	description: 'unmount with outro: true plays the local outros of elements directly in the root instance and in a child instance rendered at its top level, but not those inside a nested block (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>mount</button><button>unmount</button><div></div>',

	async test({ target, assert, flushSync, raf, logs }) {
		const [mount, unmount] = target.querySelectorAll('button');
		mount.click();
		flushSync();
		raf.tick(10);
		unmount.click();
		flushSync();
		raf.tick(60);
		assert.htmlEqual(
			target.querySelector('div').innerHTML,
			'<p style="opacity: 0.5;">top</p><b style="opacity: 0.5;">inner</b><span>nested</span>'
		);
		raf.tick(200);
		await Promise.resolve();
		assert.htmlEqual(target.querySelector('div').innerHTML, '');
		assert.deepEqual(logs, ['resolved']);
	}
});
