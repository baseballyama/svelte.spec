<script>
	import Child from './Child.svelte';
	import { shared } from './shared.svelte.js';
	let show = $state(true);
	let read;
	function slow() {
		return { duration: 1000, css: (t) => `opacity: ${t}` };
	}
</script>

{#if show}
	<div out:slow><Child register={(fn) => (read = fn)} /></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => shared.count++}>inc</button>
<button onclick={() => console.log('read ' + read())}>read</button>
