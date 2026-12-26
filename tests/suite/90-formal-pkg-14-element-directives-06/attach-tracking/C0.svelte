<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state({ x: 1, y: 1 });
	let v2 = $state(1);
	const d0 = $derived((v2 % 2));
	function f0(el, arg) { host(el); log('a', v0); log('tracking', $effect.tracking()); return () => { log('a gone', v2); }; }
	function f1(el, arg) { host(el); log('b', (v0 ? v1.x : v1.y)); untrack(() => { log('quiet', v2); }); }
	function f2(el, arg) { host(el); log('c', d0); return () => { log('c gone'); }; }
	function f3(el, arg) { host(el); log('act', arg); const made = { update(arg) { method(this === made, arguments, 1); log('act.update', arg); }, destroy() { method(this === made, arguments, 0); log('act.destroy'); } }; return made; }
	function p0() { log('expr 0'); return f0; }
	function p1() { log('expr 1', v2); return f1; }
	function p2() { log('param', v2); return v2; }
	function p3() { log('expr 3'); return f2; }
	let shown = $state(true);
	const ops = [
		() => { v1.x = 2; },
		() => { v1.y = 2; },
		() => { v0 = 2; },
		() => { v2 = 3; },
		() => { v2 = 4; },
		() => { v0 = 0; },
		() => { v1.x = 3; },
		() => { v1.y = 3; },
		() => { v0 = 0; },
		() => { shown = false; },
		() => { v0 = 5; v2 = 5; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()} {@attach p1()} use:f3={p2()} {@attach p3()}></p>{/if}
