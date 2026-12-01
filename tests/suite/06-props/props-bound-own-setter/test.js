import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.bound.own-setter'],
	description: 'An own setter on a props object passed to mount makes the prop bound; an inherited setter does not (no server mode: mount is client-only)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		flushSync();
		const [first, second] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(first.outerHTML + second.outerHTML, '<button>1</button><button>1</button>');
		first.click();
		second.click();
		flushSync();
		assert.htmlEqual(first.outerHTML + second.outerHTML, '<button>5</button><button>5</button>');
		assert.htmlEqual(output.innerHTML, '5 1');
		assert.deepEqual(logs, [['own setter', 5]]);
	}
});
