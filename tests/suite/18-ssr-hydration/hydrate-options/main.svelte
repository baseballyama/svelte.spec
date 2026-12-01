<script>
	import { hydrate, unmount, flushSync, getContext } from 'svelte';
	import Self from './main.svelte';
	let { label = 'default' } = $props();
	const c = getContext('c') ?? 'none';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{label} {c}</p>
