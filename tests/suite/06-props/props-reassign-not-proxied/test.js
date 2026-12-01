import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.not-proxied', 'props.mutate.plain'],
	description: 'An object assigned to a non-bindable prop, or passed as a plain object, is not deeply reactive',
	kind: 'runtime',
	html: '<button>assign</button><button>mutate</button><p>0</p>',

	test({ target, assert, flushSync }) {
		const [assign, mutate] = target.querySelectorAll('button');
		mutate.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>assign</button><button>mutate</button><p>0</p>');
		assign.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>assign</button><button>mutate</button><p>10</p>');
		mutate.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>assign</button><button>mutate</button><p>10</p>');
	}
});
