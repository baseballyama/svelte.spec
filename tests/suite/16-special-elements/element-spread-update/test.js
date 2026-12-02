import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.attributes'],
	description: 'Spread and boolean attributes of svelte:element are applied and updated as on a regular element; attributes missing from a new spread value are removed',
	kind: 'runtime',
	html: '<button disabled type="button" data-named="foo">spread</button><button>bool</button><p>change</p>',
	test({ target, flushSync, assert }) {
		const [spread, bool] = target.querySelectorAll('button');
		assert.equal(spread.disabled, true);
		assert.equal(bool.disabled, false);
		target.querySelector('p').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button type="submit">spread</button><button disabled>bool</button><p>change</p>');
		assert.equal(spread.disabled, false);
		assert.equal(spread.type, 'submit');
		assert.equal(spread.dataset.named, undefined);
		assert.equal(bool.disabled, true);
	}
});
