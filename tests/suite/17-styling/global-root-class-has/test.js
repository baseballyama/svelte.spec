import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.root'],
	description: 'A compound selector of :root and a class or attribute selector with :has(...) does not receive the scope requirement: it matches the document element',
	kind: 'runtime',

	test({ target, assert, window, document }) {
		const flags = () => {
			const style = window.getComputedStyle(document.documentElement);
			return ['--a', '--b', '--c', '--d'].map((name) => style.getPropertyValue(name).trim());
		};
		const had = document.documentElement.classList.contains('dark');
		assert.equal(had, false);
		assert.deepEqual(flags(), ['', '', '', '']);
		document.documentElement.classList.add('dark');
		document.documentElement.setAttribute('data-q', '');
		try {
			assert.deepEqual(flags(), ['yes', 'yes', 'yes', 'yes']);
		} finally {
			document.documentElement.classList.remove('dark');
			document.documentElement.removeAttribute('data-q');
		}
	}
});
