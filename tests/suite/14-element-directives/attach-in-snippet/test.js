import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.cleanup'],
	description: 'An attach tag inside a snippet is applied to every element the snippet renders and cleaned up when that render is removed',
	kind: 'runtime',
	html: '<button>add</button><button>shift</button><div><span>a</span></div>',
	test({ target, assert, logs, flushSync }) {
		const [add, shift] = target.querySelectorAll('button');
		add.click();
		flushSync();
		shift.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>shift</button><div><span>b</span></div>');
		assert.deepEqual(logs, [['attach', 'a', 'DIV'], ['attach', 'b', 'DIV'], ['cleanup', 'a']]);
	}
});
