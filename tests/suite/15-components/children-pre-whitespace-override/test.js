import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-preserve-whitespace', 'snippet.props.children-override'],
	description: 'Inside a pre element, white space content next to a children snippet block is passed as the children prop instead of the snippet',
	kind: 'runtime',

	test({ target, assert }) {
		const [a, b] = target.querySelectorAll('i');
		assert.match(/** @type {string} */ (a.textContent), /^\[\s*\]$/);
		assert.equal(b.textContent, '[snippet]');
	}
});
