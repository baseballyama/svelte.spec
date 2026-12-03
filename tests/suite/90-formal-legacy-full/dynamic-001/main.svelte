<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	const values = [B, C, A, A, A, A, B];
	let i = 0;
	let current = values[0];
	let Static = values[0];
</script>

<svelte:component this={current} tag="dyn" />
<Static tag="static" />
<button on:click={() => { i += 1; current = values[i]; Static = values[i]; }}>next</button>
