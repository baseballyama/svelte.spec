import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.ondestroy.server'],
	description: "During server rendering, every onDestroy callback registered while the template is rendered is called, also when the template is rendered again because a child assigned a binding (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],

	testServer({ html, assert, logs }) {
		assert.htmlEqual(html, '<p>set</p>');
		const count = (name) => logs.filter((entry) => entry === name).length;
		assert.ok(count('create') >= 1);
		assert.equal(count('destroy'), count('create'));
	}
});
