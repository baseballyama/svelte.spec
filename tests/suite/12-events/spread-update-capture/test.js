import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.update', 'event.spread.delegated'],
	description: 'A delegated spread handler and a capture-suffixed spread handler are both replaced when the spread object changes, and the capture handler stops being called when it becomes undefined (ported from runtime-runes/event-attribute-spread-update)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button class="change">change</button><button class="remove">remove</button><button class="target">0 / 0</button>',
	test({ target, assert, flushSync }) {
		const t = target.querySelector('.target');
		t.click();
		flushSync();
		assert.htmlEqual(t.innerHTML, '1 / 1');
		target.querySelector('.change').click();
		flushSync();
		t.click();
		flushSync();
		assert.htmlEqual(t.innerHTML, '3 / 3');
		target.querySelector('.remove').click();
		flushSync();
		t.click();
		flushSync();
		assert.htmlEqual(t.innerHTML, '5 / 3');
	}
});
