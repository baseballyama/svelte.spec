import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.ownkeys", "state.proxy.delete"],
	description: "A child effect adds a key to a state proxy and its teardown deletes it; readers of the keys follow (adapted from runtime-runes/state-proxy-version)",
	kind: 'runtime',
	html: '<button>toggle</button><div>Item</div><p>[test]</p>',
	ssrHtml: '<button>toggle</button><div>Item</div><p>[]</p>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>[]</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div>Item</div><p>[test]</p>');
	}
});
