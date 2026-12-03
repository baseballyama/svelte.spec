<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let s0 = 1;
	console.log('S0');
	beforeUpdate(() => console.log('B0'));
	afterUpdate(() => console.log('A0'));
</script>

<C1 p0={s0} p1={s0} />
<C2 p0={s0} p1={s0} />
<p id="c0">{s0}</p>
<button id="b0-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
