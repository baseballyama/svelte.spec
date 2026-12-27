import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.default-value'],
	description:
		'Server rendering outputs defaultValue as value and defaultChecked as checked also for an input whose tag name has upper-case letters (expected failure on the server: the reference omits them)',
	kind: 'runtime',
	modes: ['client', 'server'],
	test({ target, assert }) {
		const [a, b] = target.querySelectorAll('input');
		assert.deepEqual([a.value, b.checked], ['q', true]);
	},
	testServer({ html, assert }) {
		assert.htmlEqual(html, '<input value="q"> <input type="checkbox" checked="">');
	}
});
