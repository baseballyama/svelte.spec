import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-each-3 (and transition-each-4, without its effect logs)
export default defineTest({
	spec: ['transition.reverse.outro-to-intro', 'transition.outro.resume'],
	description: 'When a branch whose outro is running is selected again, its content is kept and brought up to date with the state changed while it was being removed',
	kind: 'runtime',
	html: '<button>toggle</button><div><span>1</span><span>2</span><span>3</span></div>',

	async test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		raf.tick(250);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div style="opacity: 0.5;"><span>1</span><span>2</span><span>3</span></div>');
		const div = target.querySelector('div');

		await Promise.resolve();
		flushSync();
		assert.equal(target.querySelector('div'), div);
		raf.tick(500);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><span>3</span><span>4</span></div>');
	}
});
