import { defineTest } from '#harness';

const buttons = '<button>fulfil</button><button>renew</button>';

// ported from svelte/tests/runtime-legacy/samples/transition-js-await-block and transition-js-await-block-outros
export default defineTest({
	spec: ['transition.reverse.intro-to-outro', 'transition.intro.local', 'transition.outro.local', 'transition.outro.wait'],
	description: 'When an await block switches branches during the intro of the current branch, that intro reverses into its outro from the progress reached while the new branch plays its intro from 0',
	kind: 'runtime',
	ssrHtml: buttons + '<p class="pending">loading...</p>',

	async test({ target, assert, flushSync, raf, mode }) {
		const [fulfil, renew] = target.querySelectorAll('button');
		const settle = async () => {
			await new Promise((r) => setTimeout(r, 0));
			flushSync();
		};
		if (mode === 'client') {
			raf.tick(0);
			assert.htmlEqual(target.innerHTML, buttons + '<p class="pending" foo="0.0">loading...</p>');
			raf.tick(50);
			assert.htmlEqual(target.innerHTML, buttons + '<p class="pending" foo="0.5">loading...</p>');
		} else {
			raf.tick(50);
		}

		fulfil.click();
		await settle();
		raf.tick(80);
		const pending = /** @type {Element} */ (target.querySelector('.pending'));
		const then = /** @type {Element} */ (target.querySelector('.then'));
		if (mode === 'client') assert.equal(pending.getAttribute('foo'), '0.2');
		assert.equal(then.getAttribute('foo'), '0.3');
		raf.tick(150);
		assert.htmlEqual(target.innerHTML, buttons + '<p class="then" foo="1.0">42</p>');

		renew.click();
		flushSync();
		await settle();
		raf.tick(190);
		assert.equal(then.getAttribute('foo'), '0.6');
		assert.equal(/** @type {Element} */ (target.querySelector('.pending')).getAttribute('foo'), '0.4');
		fulfil.click();
		await settle();
		// the then branch is selected again during its outro: it is kept and reverses
		assert.equal(target.querySelector('.then'), then);
		raf.tick(210);
		assert.equal(then.getAttribute('foo'), '0.8');
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, buttons + '<p class="then" foo="1.0">42</p>');
	}
});
