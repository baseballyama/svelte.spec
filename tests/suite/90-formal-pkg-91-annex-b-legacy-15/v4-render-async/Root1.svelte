<svelte:options runes />

<script>
	import { getContext, setContext } from 'svelte';
	let { n: v0 } = $props();
	setContext('l', 'child');
</script>

<b>{v0}|{getContext('k')}|{getContext('l')}</b>
