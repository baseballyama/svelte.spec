<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let test = $state(42);
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<div>
	{@debug test}
	<span>something</span>
</div>
<div>
	{#snippet s()}
		
	{/snippet}
	<span>other</span>
</div>
<button onclick={() => test++}>{test}</button>
