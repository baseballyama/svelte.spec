import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.bind', 'legacy.props.bind-default'],
	description: 'A prop bound to a member expression (also of an each item) writes through to it; an undefined bound value receives the default',
	kind: 'runtime',
	html: '<button>a</button><button>child default</button><p>a child default</p>',
	test({ target, assert, flushSync }) {
		const [first, second] = target.querySelectorAll('button');
		first.click();
		second.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a!</button><button>child default!</button><p>a! child default!</p>');
	}
});
