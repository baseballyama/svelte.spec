import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.classification'],
	description: 'A binding referenced only in functions of the instance script is not legacy state, even when those functions are called from the template: the template is not updated',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>0</p><button>inc</button>');
	}
});
