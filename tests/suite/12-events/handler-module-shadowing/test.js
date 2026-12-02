import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.delegated', 'event.attach.direct', 'event.handler.this-and-arguments'],
	description: 'One function used by a delegated and a non-delegated event attribute of the same element runs for both; a handler identifier resolves to the instance declaration that shadows a module declaration of the same name (ported from runtime-runes/event-attribute-not-hoistable)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button class="a">0</button><button class="b">module0</button>',
	test({ target, assert, flushSync, window }) {
		const a = target.querySelector('.a');
		a.click();
		a.dispatchEvent(new window.MouseEvent('mouseenter'));
		target.querySelector('.b').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button class="a">2</button><button class="b">module1</button>');
	}
});
