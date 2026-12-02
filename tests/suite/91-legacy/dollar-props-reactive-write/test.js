import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-write'],
	description: 'A reactive statement can override a property of $$props; the override is replaced when the parent passes a new value, and assigning another property from a handler sets it (ported from runtime-legacy/props-reassign)',
	kind: 'runtime',
	html: '<button>increment</button><p>0 </p><button>update</button>',
	test({ target, assert, flushSync }) {
		const [inc, update] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>2 </p><button>update</button>');
		update.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>4 b</p><button>update</button>');
	}
});
