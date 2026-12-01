import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference"],
	description: "A snippet prop of a component nested in the content can read a const tag of the outer content, and a snippet prop can declare its own const tags",
	kind: "runtime",
	html: "<button>inc</button><p><p>|2</p>|3</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p><p>|4</p>|6</p>');
	}
});
