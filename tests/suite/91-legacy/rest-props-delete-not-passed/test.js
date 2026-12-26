import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.rest-props-delete'],
	description: 'A key that is deleted from $$restProps before the parent passes it stays absent when the parent passes it later',
	kind: 'runtime',
	html: '<p>{"a":1}</p><button>delete</button><button>pass</button>',
	test({ target, assert, flushSync }) {
		const [remove, pass] = target.querySelectorAll('button');
		remove.click();
		flushSync();
		pass.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>{"a":1,"c":3}</p><button>delete</button><button>pass</button>');
	}
});
