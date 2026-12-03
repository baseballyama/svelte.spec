<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	import C1 from './C1.svelte';
	let s0 = 1;
	let s1 = 2;
	let w = 0;
	console.log('S0');
	$: console.log('R0', s0, s1);
	beforeUpdate(() => console.log('B0'));
	onMount(() => console.log('M0'));
	afterUpdate(() => {
		console.log('A0');
		w = (s0 + s1 + w + 2) % 3;
	});
</script>

<C1 p0={s0} p1={s0} />
<p id="c0">{s0} {s1} {w}</p>
<button id="b0-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b0-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
