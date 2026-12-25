<script>
	import Child from './Child.svelte';

	let show = $state(true);
	let read = $state(true);
	let get = $state.raw(() => 0);
</script>

{#if show}<Child expose={(fn) => (get = fn)} />{/if}
{#if read}<output>{get()}</output>{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => (read = !read)}>read</button>
