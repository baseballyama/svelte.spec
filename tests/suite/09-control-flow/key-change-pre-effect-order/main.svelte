<script>
	import Child from './Child.svelte';
	let k = $state(1);
</script>

<button onclick={() => k++}>next</button>
{#key k}<Child value={k} />{/key}
