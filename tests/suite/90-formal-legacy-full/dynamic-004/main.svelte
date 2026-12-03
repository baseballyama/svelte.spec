<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	const values = [A, undefined, B, B, C, undefined];
	let i = 0;
	let current = values[0];
</script>

<svelte:component this={current} tag="dyn" />
<button on:click={() => { i += 1; current = values[i]; }}>next</button>
