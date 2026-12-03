import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.ownkeys', 'state.array.truncate', 'sec-stateproxyset'],
	description: 'Assigning a smaller length re-runs an effect that read the keys of the array with Reflect.ownKeys, which reads only the version of the proxy (client and hydrate only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>truncate</button><output>0,1,2,length</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '0,length');
	}
});
