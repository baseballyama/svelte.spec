<script>
	import Child from './Child.svelte';
	const shared = $state({ count: 1 });
	let show = $state(true);
	let read;
</script>

{#if show}
	<Child {shared} register={(fn) => (read = fn)} />
{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => shared.count++}>inc</button>
<button onclick={() => console.log('read ' + read())}>read</button>
