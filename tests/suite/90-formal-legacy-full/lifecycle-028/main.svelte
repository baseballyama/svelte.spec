<script>
	import { beforeUpdate } from 'svelte';
	import C1 from './C1.svelte';
	let s0 = 0;
	let u = 0;
	console.log('S0');
	$: console.log('R0', s0);
	beforeUpdate(() => {
		console.log('B0');
		u = (s0 + u + 1) % 3;
	});
</script>

<C1 p0={u} p1={u} />
<p id="c0">{s0} {u}</p>
<button id="b0-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
