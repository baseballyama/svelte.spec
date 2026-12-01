import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.tag-toggle'],
	description: 'The element is created when the tag becomes a string and removed when it becomes falsy',
	kind: 'runtime',
	html: '<button>toggle</button>',
	test({ target, flushSync, assert }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<em>content</em><button>toggle</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
