<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';

	let count = 1;
	let label;
</script>

<button on:click={() => { count += 1; label = 'set'; }}>inc</button>
<Child {count} {label} />
