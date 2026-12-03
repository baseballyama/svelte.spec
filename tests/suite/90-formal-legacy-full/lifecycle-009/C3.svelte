<script>
	import { afterUpdate } from 'svelte';
	import C4 from './C4.svelte';
	export let p0;
	let s0 = 0;
	let w = 0;
	console.log('S3');
	$: console.log('R3', s0);
	afterUpdate(() => {
		console.log('A3');
		w = (w + p0 + 1) % 3;
	});
</script>

<C4 p0={s0} p1={p0} />
<p id="c3">{s0} {w} {p0}</p>
<button id="b3-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
