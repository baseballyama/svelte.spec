import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.default-value'],
	description: 'A value or checked attribute whose value is null or undefined is absent, so the server renders defaultValue or defaultChecked, which the client shows (expected failure on the server: the reference omits the default whenever the other attribute is written)',
	kind: 'runtime',

	test({ target, assert }) {
		const [a, b, c, d] = target.querySelectorAll('input');
		assert.deepEqual([a.value, b.value, c.checked, d.value], ['fallback', 'fallback', true, 'given']);
	},

	testServer({ html, assert }) {
		assert.htmlEqual(
			html,
			'<input value="fallback"><input value="fallback"><input type="checkbox" checked=""><input value="given">'
		);
	}
});
