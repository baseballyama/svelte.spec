import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.value', 'html.select.value-update'],
	description: 'For a select without multiple, a value attribute that is null (static or reactive) selects no option, also when an option has the selected attribute; a value that changes to undefined selects no option. (The selection for a value that is undefined when the select is created is implementation-defined and not checked.) Hydration applies the client rule to the server output',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const [a, u] = target.querySelectorAll('button');
		const [s1, s2, s3] = target.querySelectorAll('select');
		assert.equal(s2.selectedIndex, -1);
		assert.equal(s3.selectedIndex, -1);
		a.click();
		flushSync();
		assert.equal(s1.selectedIndex, 0);
		u.click();
		flushSync();
		assert.equal(s1.selectedIndex, -1);
	}
});
