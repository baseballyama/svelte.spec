import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.classification', 'legacy.template.unmarked'],
	description: 'A binding that is updated and referenced anywhere in the template (here only in an event handler) is legacy state, so an unmarked template expression that reads it through a function is updated',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><button>inc</button>');
	}
});
