import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-write'],
	description: 'Assigning a property of $$props overrides it locally until the parent passes a new value, and invalidates every reader of $$props',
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
