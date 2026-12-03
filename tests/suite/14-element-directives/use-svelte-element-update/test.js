import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.svelte-element', 'use.update', 'use.destroy'],
	description: 'On svelte:element, a parameter change calls update on the current element; a tag change destroys the action and applies it to the new element; a nullish tag destroys it',
	kind: 'runtime',
	html: '<button>opt</button><button>h2</button><button>none</button><h1>tag is h1.</h1>',
	test({ target, assert, logs, flushSync }) {
		const [opt, h2, none] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['create: H1,h1,opt1']);
		opt.click();
		flushSync();
		assert.deepEqual(logs.slice(1), ['update: h1,opt2']);
		h2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>opt</button><button>h2</button><button>none</button><h2>tag is h2.</h2>');
		// the order of the teardown on the old element and the setup on the new element is not specified
		assert.deepEqual(logs.slice(2).sort(), ['create: H2,h2,opt2', 'destroy']);
		none.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>opt</button><button>h2</button><button>none</button>');
		assert.deepEqual(logs.slice(4), ['destroy']);
	}
});
