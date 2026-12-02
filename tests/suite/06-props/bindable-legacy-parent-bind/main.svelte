<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';

	let value = 'parent';
</script>

<Child bind:value />
<p>{value}</p>
<button on:click={() => (value = 'again')}>parent</button>
