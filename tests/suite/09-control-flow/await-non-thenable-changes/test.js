import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.non-thenable', 'await.then-update', 'await.thenable', 'await.server.value'],
	description: 'When the value changes between undefined, a number, null and an object whose then is not callable, the then branch shows each value and no pending branch is rendered (svelte test await-non-promise)',
	kind: 'runtime',
	html: '<button>number</button><button>null</button><button>object</button><p>undefined:undefined</p>',

	test({ target, assert, flushSync }) {
		const [number, nul, object] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		number.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, 'number:1');
		nul.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, 'object:null');
		object.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, 'object:[object Object]');
		number.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, 'number:1');
	}
});
