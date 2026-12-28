<script>
	import Child from './Child.svelte';

	const never = new Promise(() => {});
</script>

{#await never}
	<Child />
	{#await never}<i>wait</i>{/await}
{/await}
