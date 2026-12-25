<script module>
	import { item, log, show } from './log.js';
	item('main.svelte', 'module', 0);
	import Child from './Child.svelte';
	item('main.svelte', 'module', 1);
	export const ofModule = 1;
</script>

<script>
	item('main.svelte', 'instance', 0);
	import { Named } from './named.js';
	item('main.svelte', 'instance', 1);
	let first = $state();
	item('main.svelte', 'instance', 2);
	let second = $state.raw();
	item('main.svelte', 'instance', 3);
	export function set(v) { first.n = v; }
	item('main.svelte', 'instance', 4);
	export function add(v) { second.box.v += v; }
	item('main.svelte', 'instance', 5);
	export function look() { return first.n + ' ' + second.n + ' ' + second.label + ' ' + first.ofChild; }
</script>

<p>{show('main.svelte', 0, first?.n)}</p>
<p>{show('main.svelte', 1, second?.box.v)}</p>
<p>{show('main.svelte', 2, first === second)}</p>
<p>{show('main.svelte', 3, Child === Named)}</p>
<Child bind:this={first} />
<Named bind:this={second} />
