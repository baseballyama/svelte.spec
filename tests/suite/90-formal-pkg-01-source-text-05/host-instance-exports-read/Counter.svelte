<script module>
	import { item, log, show } from './log.js';
	item('Counter.svelte', 'module', 0);
	let clicks = 0;
	item('Counter.svelte', 'module', 1);
	export function click() { clicks += 1; tracked += 10; }
	item('Counter.svelte', 'module', 2);
	let tracked = $state(0);
</script>

<script>
	item('Counter.svelte', 'instance', 0);
	let n = $state(1);
	item('Counter.svelte', 'instance', 1);
	let big = $state.raw({ v: 1 });
	item('Counter.svelte', 'instance', 2);
	let plain = 'p';
	item('Counter.svelte', 'instance', 3);
	const twice = $derived(n + n);
	item('Counter.svelte', 'instance', 4);
	export const constant = { k: 'c' };
	item('Counter.svelte', 'instance', 5);
	export function add(by, text) { n += by; plain += text; log(n); return twice; }
	item('Counter.svelte', 'instance', 6);
	export function replace(v) { big = { v: v }; }
	item('Counter.svelte', 'instance', 7);
	export { n, big, plain, twice as double, clicks, tracked };
</script>

<p>{show('Counter.svelte', 0, n)}</p>
<p>{show('Counter.svelte', 1, clicks)}</p>
