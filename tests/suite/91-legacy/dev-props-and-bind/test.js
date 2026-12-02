import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.bind', 'legacy.props.bind-default', 'legacy.props.update', 'legacy.props.rest-props'],
	description: 'In development mode, legacy props, bindings, defaults and $$restProps behave as in production mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>default 1</button><p>extra</p><button>o</button><span>default</span>',
	test({ target, assert, flushSync }) {
		const [child, o] = target.querySelectorAll('button');
		child.click();
		o.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>default! 2</button><p>extra</p><button>o</button><span>default!</span>');
	}
});
