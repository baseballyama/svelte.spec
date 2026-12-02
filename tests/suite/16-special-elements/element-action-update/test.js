import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.attributes', 'svelte-element.tag-change', 'svelte-element.tag-toggle'],
	description: 'An action on svelte:element is updated when its parameter changes, destroyed and created anew on the new element when the tag changes, and destroyed when the tag becomes falsy',
	kind: 'runtime',
	html: '<h1>tag is h1.</h1><button>opt</button><button>h2</button><button>none</button>',
	test({ target, flushSync, logs, assert }) {
		const [opt, h2, none] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['create h1 h1,opt1']);
		opt.click();
		flushSync();
		assert.deepEqual(logs, ['create h1 h1,opt1', 'update h1,opt2']);
		h2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<h2>tag is h2.</h2><button>opt</button><button>h2</button><button>none</button>');
		assert.deepEqual(logs.slice(2), ['destroy', 'create h2 h2,opt2']);
		none.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>opt</button><button>h2</button><button>none</button>');
		assert.deepEqual(logs.slice(4), ['destroy']);
	}
});
