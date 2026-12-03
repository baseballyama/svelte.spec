import { defineTest } from '#harness';

const sleep = (/** @type {number} */ ms) => new Promise((r) => setTimeout(r, ms));

export default defineTest({
	spec: ['transition.intro.async', 'transition.intro.mount-option'],
	description: 'With experimental.async, mount() with intro false plays no intro for the elements of the initial render even when they are shown only after a top-level await of the script, an await expression of the template, or the pending snippet of a boundary; with intro true, their local and global intros play',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<div class="off"></div><div class="on"></div><button>false</button><button>true</button>',

	async test({ target, assert, flushSync, tick, logs }) {
		const [off, on] = target.querySelectorAll('button');
		const [offTarget, onTarget] = target.querySelectorAll('div');
		const texts = (/** @type {Element} */ el) => [...el.querySelectorAll('div')].map((d) => d.textContent);

		off.click();
		flushSync();
		await sleep(30);
		await tick();
		assert.deepEqual(texts(offTarget), ['script', 'template', 'boundary']);
		assert.deepEqual(logs, []);

		on.click();
		flushSync();
		await sleep(30);
		await tick();
		assert.deepEqual(texts(onTarget), ['script', 'template', 'boundary']);
		assert.deepEqual(
			[...logs].sort(),
			[
				'intro boundary-global',
				'intro boundary-local',
				'intro script-global',
				'intro script-local',
				'intro template-global',
				'intro template-local'
			]
		);
	}
});
