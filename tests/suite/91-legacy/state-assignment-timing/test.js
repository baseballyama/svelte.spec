import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'An assignment of legacy state is reflected in the DOM at the next flush, not synchronously',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>0</button>',
	async test({ target, assert, flushSync, tick }) {
		const button = target.querySelector('button');
		button.click();
		assert.htmlEqual(target.innerHTML, '<button>0</button>');
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
