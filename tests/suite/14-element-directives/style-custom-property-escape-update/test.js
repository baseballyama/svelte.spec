import { defineTest } from '#harness';

function check(assert, div, value) {
	assert.deepEqual([...div.attributes].map((a) => a.name), ['style']);
	assert.equal(div.style.getPropertyValue('--css-variable').trim(), value);
}

export default defineTest({
	spec: ['style.custom-property', 'style.update', 'style.server'],
	description: 'A custom property value containing double and single quotes does not break out of the style attribute, on the server, on mount and after an update (ported from runtime-legacy/inline-style-directive-escape)',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const div = target.querySelector('div');
		check(assert, div, `" onload="alert('uhoh')" data-nothing="not important`);
		target.querySelector('button').click();
		flushSync();
		check(assert, div, `" onload="alert('uhoh2')" data-nothing="not important`);
	},
	testServer({ html, assert }) {
		const template = document.createElement('template');
		template.innerHTML = html;
		check(assert, template.content.querySelector('div'), `" onload="alert('uhoh')" data-nothing="not important`);
	}
});
