<script>
	import Child from './Child.svelte';
	let count = $state(0);
</script>

<button onclick={() => count++}>change</button>
<svelte:boundary onerror={(e) => console.log('outer onerror ' + e.message)}>
	<Child {count} />
	{#snippet failed()}<p>outer failed</p>{/snippet}
</svelte:boundary>
