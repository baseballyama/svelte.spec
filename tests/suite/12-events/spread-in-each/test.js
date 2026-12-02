import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.update', 'event.spread.handler'],
	description: 'Spread event handlers of elements in a keyed each block are updated when the items are replaced and reordered, including changes to null and undefined',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button class="item">1</button><button class="item">2</button><button class="change">change</button>',
	test({ target, assert, logs, flushSync, window }) {
		const fire = () => {
			for (const b of target.querySelectorAll('.item')) {
				b.click();
				b.dispatchEvent(new window.Event('ping'));
			}
		};
		fire();
		target.querySelector('.change').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button class="item">2</button><button class="item">1</button><button class="change">change</button>');
		fire();
		assert.deepEqual(logs, ['a1', 'pa1', 'b1', 'pb1', 'b2', 'pa2']);
	}
});
