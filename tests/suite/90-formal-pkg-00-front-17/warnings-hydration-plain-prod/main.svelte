<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { value = 'a.png' } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<img alt="" src={value} />
<div>
	{@html value}
</div>
