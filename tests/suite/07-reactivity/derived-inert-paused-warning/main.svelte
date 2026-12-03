<script>
	import Child from './Child.svelte';
	const shared = $state({ count: 1 });
	let show = $state(true);
	let read;
	function slow() {
		return { duration: 1000, css: (t) => `opacity: ${t}` };
	}
</script>

{#if show}
	<div out:slow><Child {shared} register={(fn) => (read = fn)} /></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => shared.count++}>inc</button>
<button onclick={() => console.log('read ' + read())}>read</button>
