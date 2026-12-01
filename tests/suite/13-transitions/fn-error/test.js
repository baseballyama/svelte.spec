import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.error'],
	description: 'An exception thrown by a transition function for an intro or an outro is handled by the nearest enclosing error boundary',
	kind: 'runtime',
	html: '<button>intro</button><button>outro</button><p class="outro"></p>',

	test({ target, assert, flushSync, logs }) {
		const [intro, outro] = target.querySelectorAll('button');
		intro.click();
		flushSync();
		assert.deepEqual(logs, ['caught boom intro']);

		outro.click();
		flushSync();
		assert.deepEqual(logs, ['caught boom intro', 'caught boom outro']);
		assert.htmlEqual(target.innerHTML, '<button>intro</button><button>outro</button><i>intro failed</i><i>outro failed</i>');
	}
});
