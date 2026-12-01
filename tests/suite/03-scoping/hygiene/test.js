import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.hygiene"],
	description: "User names that an implementation might use internally still denote the user bindings",
	kind: 'runtime',
	html: "<button>r</button><p>ftnaptpegspupofcsbeaiitcbrerrples</p><span>r1t</span>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>r!</button><p>ftnaptpegspupofcsbeaiitcbrerrples</p><span>r!1t</span>');
	}
});
