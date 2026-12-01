import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.defaults", "snippet.params.reactive"],
	description: "When an argument changes between undefined and a value, the default value is applied again, in place",
	kind: "runtime",
	html: "<button>toggle</button><p>def</p>",

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		const p = target.querySelector('p');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>x</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>def</p>');
		assert.equal(target.querySelector('p'), p);
	}
});
