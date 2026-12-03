<script>
	import { beforeUpdate, onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let s0 = 0;
	let s1 = 0;
	let u = 0;
	console.log('S0');
	$: console.log('R0', s1, u);
	beforeUpdate(() => {
		console.log('B0');
		u = (s0 + 1) % 3;
	});
	onMount(() => console.log('M0'));
</script>

<C1 p0={s1} />
<C2 p0={u} p1={s0} />
<p id="c0">{s0} {s1} {u}</p>
<button id="b0-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b0-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
