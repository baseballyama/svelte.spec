<script>
	import Child from './Child.svelte';
	import { shared } from './shared.svelte.js';
	let show = $state(true);
	let read;
</script>

{#if show}
	<Child register={(fn) => (read = fn)} />
{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => shared.count++}>inc</button>
<button onclick={() => console.log('read ' + read())}>read</button>
