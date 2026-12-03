import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.mutation-unbound'],
	description: 'Mutating a prop that the parent did not bind (a nested property) updates every expression of the child that reads the prop, does not invalidate the parent, and the prop takes the next value the parent passes',
	kind: 'runtime',
	html: '<button>0</button><span>{"a":{"n":0}}</span><p>0</p><button class="replace">replace</button>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><span>{"a":{"n":1}}</span><p>0</p><button class="replace">replace</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><span>{"a":{"n":2}}</span><p>0</p><button class="replace">replace</button>');
		target.querySelector('.replace').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>10</button><span>{"a":{"n":10}}</span><p>10</p><button class="replace">replace</button>');
	}
});
