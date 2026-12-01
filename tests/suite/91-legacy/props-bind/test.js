import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.bind', 'legacy.props.bind-default'],
	description: 'A prop is bindable; when the bound value is undefined, the default is written back to the parent',
	kind: 'runtime',
	html: '<button>child default</button><p>child default</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>from child</button><p>from child</p>');
	}
});
