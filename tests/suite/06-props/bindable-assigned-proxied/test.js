import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.assign.proxy'],
	description: 'An object assigned to an unbound bindable prop becomes deeply reactive',
	kind: 'runtime',
	html: '<button>assign</button><button>mutate</button><p></p>',

	test({ target, assert, flushSync }) {
		const [assign, mutate] = target.querySelectorAll('button');
		assign.click();
		flushSync();
		mutate.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>assign</button><button>mutate</button><p>11</p>');
	}
});
