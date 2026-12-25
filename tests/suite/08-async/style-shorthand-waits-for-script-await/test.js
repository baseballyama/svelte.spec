import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend', 'style.shorthand'],
	description: 'An element with a `style:` directive shorthand that names a variable set after a top-level await is shown with its value once the script has resumed',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div style="color: red;"></div>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.equal(target.querySelector('div').style.color, 'red');
	}
});
