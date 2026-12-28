import { fork, flushSync, mount } from 'svelte';
import { code, late } from './code.js';
import Fail4 from './Fail4.svelte';
import Fail5 from './Fail5.svelte';

let n = $state(0);
/** @param {() => unknown} f */
function inEffect(f) {
	let result;
	const destroy = $effect.root(() => {
		$effect(() => {
			result = code(f);
		});
	});
	flushSync();
	destroy();
	return result;
}
/** @param {any} C */
function reported(C) {
	let result;
	mount(C, { target: document.createElement('div'), props: { report: (c) => (result ??= c) } });
	return result;
}
/** @param {any} C */
function mounted(C) {
	return code(() => {
		mount(C, { target: document.createElement('div') });
		flushSync();
	});
}
export async function all() {
	const codes = {};
	codes['async.derived.orphan'] = await late(async () => {
		const d = $derived(await Promise.resolve(n));
		return d;
	});
	codes['async.script.function-context-lost'] = await late(async () => {
		await 0;
		$effect(() => {});
	});
	codes['async.fork.commit-discarded'] = await late(() => {
		const f = fork(() => {
			n = 1;
		});
		f.discard();
		return f.commit();
	});
	codes['async.fork.timing'] = inEffect(() => fork(() => {}));
	codes['an async derived before its first await'] = reported(Fail4);
	codes['context.set.after-init'] = mounted(Fail5);
	return codes;
}
