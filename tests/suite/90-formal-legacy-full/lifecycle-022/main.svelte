<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	let s0 = 2;
	let w = 0;
	console.log('S0');
	beforeUpdate(() => console.log('B0'));
	onMount(() => console.log('M0'));
	afterUpdate(() => {
		console.log('A0');
		w = (w + 1) % 3;
	});
</script>

<C1 p0={s0} p1={w} />
<C3 p0={s0} />
<p id="c0">{s0} {w}</p>
<button id="b0-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
