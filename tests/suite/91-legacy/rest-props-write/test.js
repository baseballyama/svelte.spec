import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-write'],
	description: 'Assigning a property of $$restProps (also from a reactive statement) overrides it locally and invalidates the readers of $$restProps',
	kind: 'runtime',
	html: '<button>increment</button><p>0 c</p><button>update</button>',
	test({ target, assert, flushSync }) {
		const [inc, update] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>1 c</p><button>update</button>');
		update.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>1 b c</p><button>update</button>');
	}
});
