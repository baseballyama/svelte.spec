import { defineTest } from '#harness';
import { serialize } from './renderer.js';
export default defineTest({
	spec: ['renderer.probe'],
	kind: 'runtime',
	compileOptions: {"experimental":{"customRenderer":true}},
	test({ target, assert, flushSync, instance, mode, logs }) {
		console.error(mode, JSON.stringify(logs), target.innerHTML, serialize(target));
		const roots = target.querySelectorAll('custom-root');
		const st = roots[0].__state;
		console.error('parent0', roots[0].parentNode?.nodeName, 'ctx', Object.keys(roots[0].__ctx ?? {}));
		instance.set('yo'); flushSync();
		console.error(serialize(target));
	},
	testServer({ html, logs }) { console.error('server', JSON.stringify(html), JSON.stringify(logs)); throw new Error('show'); }
});
