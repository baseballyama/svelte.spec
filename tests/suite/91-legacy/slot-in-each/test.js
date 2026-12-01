import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props', 'legacy.let.default', 'legacy.let.rename', 'legacy.slot.multiple'],
	description: 'Slot props are exposed to the slot content through let: directives; each rendering gets its own values',
	kind: 'runtime',
	html: '<ul><li>0:a</li><li>1:b</li></ul><button>add</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<ul><li>0:a</li><li>1:b</li><li>2:c</li></ul><button>add</button>');
	}
});
