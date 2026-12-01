<script>
	import Child from './Child.svelte';
	let which = $state('a');
</script>

{#snippet a()}<i>a</i>{/snippet}
{#snippet b()}<b>b</b>{/snippet}

<button onclick={() => (which = 'b')}>b</button>
<Child content={which === 'a' ? a : b} />
