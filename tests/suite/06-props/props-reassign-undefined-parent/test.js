import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local', 'props.fallback.reapply', 'props.read.current', 'props.read.value'],
	description: 'A read after a local assignment yields the assigned value although the value in the props object is still undefined; the prop reads the props object again once the parent changes the value',
	kind: 'runtime',

	html: '<button>assign</button><p>fallback </p><button>parent</button>',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [assign, parent] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		assign.click();
		flushSync();
		assert.equal(p.textContent, 'local local');
		parent.click();
		flushSync();
		assert.equal(p.textContent, 'parent parent');
	}
});
