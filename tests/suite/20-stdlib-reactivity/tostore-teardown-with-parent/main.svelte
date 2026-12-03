<script>
	import Child from './child.svelte';

	let data = $state({ value: 'hello' });
</script>

<button onclick={() => (data = { value: 'world' })}>set</button>
<button onclick={() => (data = undefined)}>clear</button>
{#if data}
	<Child {data} />
{/if}
