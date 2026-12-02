import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element'],
	description: 'on: listeners of elements in an each block call the handler of their own item, also for items added later',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><button>add</button><p></p>',
	test({ target, assert, flushSync }) {
		let buttons = target.querySelectorAll('button');
		buttons[1].click();
		buttons[2].click();
		flushSync();
		buttons = target.querySelectorAll('button');
		buttons[0].click();
		buttons[2].click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'b,c,b');
	}
});
