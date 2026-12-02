import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.error'],
	description: 'An exception thrown while evaluating the function reference or the parameters expression of an intro or an outro is handled by the nearest enclosing error boundary',
	kind: 'runtime',
	html: '<button>ref</button><button>params</button><button>out</button><p></p>',

	test({ target, assert, flushSync, logs }) {
		const [ref, params, out] = target.querySelectorAll('button');
		ref.click();
		flushSync();
		assert.deepEqual(logs, ['caught TypeError']);
		params.click();
		flushSync();
		assert.deepEqual(logs, ['caught TypeError', 'caught params in']);
		out.click();
		flushSync();
		assert.deepEqual(logs, ['caught TypeError', 'caught params in', 'caught params out']);
		assert.htmlEqual(target.innerHTML, '<button>ref</button><button>params</button><button>out</button><i>ref failed</i><i>params failed</i><i>out failed</i>');
	}
});
