import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children', 'component.props.children-absent'],
	description: 'The content of a component element is passed as a snippet prop named children, which can be rendered several times and stays live; without content there is no children prop',
	kind: 'runtime',
	html: '<div>function<b>0</b><b>0</b></div><div>undefined</div><button>inc</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>function<b>1</b><b>1</b></div><div>undefined</div><button>inc</button>');
	}
});
