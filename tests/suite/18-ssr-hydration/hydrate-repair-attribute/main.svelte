<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { value = 'a' } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<div title={value} class="c-{value}" data-x={value === 'a' ? 'server' : null}></div>
<img alt="" src="/{value}.png" />
