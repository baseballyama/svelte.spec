<script>
	import Child from './Child.svelte';

	const uid = $props.id();
	console.log(uid);

	let show = $state(false);
</script>

<p id={uid}>{typeof uid}</p>
{#each [1, 2] as _}
	<Child />
{/each}
{#if show}
	<Child />
{/if}
<button onclick={() => (show = true)}>show</button>
