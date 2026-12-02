<script>
	import Child from './Child.svelte';
	let things = [1];
</script>

<Child>
	{#each things as thing}
		<div slot="foo">{thing}</div>
	{/each}
</Child>
