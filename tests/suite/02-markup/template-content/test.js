import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.template.content"],
	description: "template content goes into the template contents",
	kind: "runtime",
	html: "<template><p>x</p></template>",
	test: ({ target, assert }) => {
		const template = target.querySelector('template');
		assert.equal(template.childNodes.length, 0);
		assert.equal(template.content.querySelector('p').textContent, 'x');
	}
});
