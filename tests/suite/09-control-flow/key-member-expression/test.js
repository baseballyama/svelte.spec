import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.same', 'key.change'],
	description: 'A key block keyed by a property keeps its content when other properties change or the object is replaced by one with the same key, and recreates it when the property changes (svelte test key-block-expression-2)',
	kind: 'runtime',
	html: '<button>mutate</button><button>reassign</button><button>change key</button><p><span>3</span></p>',

	test({ target, assert, flushSync }) {
		const [mutate, reassign, change] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const span = p.querySelector('span');
		mutate.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>5</span>');
		assert.equal(p.querySelector('span'), span);
		reassign.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>7</span>');
		assert.equal(p.querySelector('span'), span);
		change.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>7</span>');
		assert.notEqual(p.querySelector('span'), span);
	}
});
