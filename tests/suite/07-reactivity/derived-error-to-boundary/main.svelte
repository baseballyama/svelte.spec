<script>
	import Child from './Child.svelte';
	let n = $state(0);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<Child {n} />
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
