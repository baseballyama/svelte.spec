<script>
	import Child from './Child.svelte';
	const shared = $state({ n: 0 });
	let show = $state(true);
	let stop;
</script>

<button onclick={() => shared.n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => stop()}>stop</button>
{#if show}
	<Child {shared} register={(fn) => (stop = fn)} />
{/if}
