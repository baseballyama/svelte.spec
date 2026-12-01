import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.children", "snippet.props.children-reactive"],
	description: "Content inside a component becomes the children snippet, evaluated in the parent scope and reactive",
	kind: "runtime",
	html: "<button>clicked <b>0</b></button>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicked <b>1</b></button>');
	}
});
