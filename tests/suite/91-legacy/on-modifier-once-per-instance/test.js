import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.once'],
	description: 'The once state belongs to each listener: the same once directive in two component instances, and in two iterations of an each block, fires once per element (ported from runtime-legacy/event-handler-modifier-once-duplicated)',
	kind: 'runtime',
	html: '<button>0</button><button>0</button><span>a</span><span>b</span>',
	test({ target, assert, flushSync, logs, window }) {
		const buttons = target.querySelectorAll('button');
		const event = () => new window.MouseEvent('click', { bubbles: true });
		buttons[0].dispatchEvent(event());
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>0</button><span>a</span><span>b</span>');
		buttons[1].dispatchEvent(event());
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button><span>a</span><span>b</span>');
		buttons[0].dispatchEvent(event());
		buttons[1].dispatchEvent(event());
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button><span>a</span><span>b</span>');

		const [a, b] = target.querySelectorAll('span');
		a.dispatchEvent(event());
		b.dispatchEvent(event());
		a.dispatchEvent(event());
		b.dispatchEvent(event());
		assert.deepEqual(logs, ['a', 'b']);
	}
});
