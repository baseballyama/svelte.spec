import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.memoized'],
	description: 'Inside a keyed each block, a handler expression containing a call uses the current value of the item after the item changes and the items are reordered',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>a</button><button>b</button><button class="rename">rename</button>',
	test({ target, assert, logs, flushSync }) {
		let [a, b] = target.querySelectorAll('button:not(.rename)');
		a.click();
		b.click();
		target.querySelector('.rename').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>b</button><button>c</button><button class="rename">rename</button>');
		[b, a] = target.querySelectorAll('button:not(.rename)');
		a.click();
		b.click();
		assert.deepEqual(logs, [['clicked', 'a'], ['clicked', 'b'], ['clicked', 'c'], ['clicked', 'b']]);
	}
});
