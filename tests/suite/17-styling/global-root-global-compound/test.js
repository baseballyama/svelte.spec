import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.root'],
	description: 'A compound selector of :root and :global(...) with :has(...) does not receive the scope requirement: it matches the document element, and only the argument of :has is scoped',
	kind: 'runtime',

	test({ target, assert, window, document }) {
		const flag = () => window.getComputedStyle(document.documentElement).getPropertyValue('--flag').trim();
		assert.equal(flag(), '');
		document.documentElement.setAttribute('data-q', '');
		try {
			assert.equal(flag(), 'yes');
		} finally {
			document.documentElement.removeAttribute('data-q');
		}
	}
});
