<svelte:options runes={true} customRenderer="./embed.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	let { m = $bindable('d') } = $props();
	const seven = action('seven');
	onMount(() => {
		log('child mount');
		return () => log('child unmount');
	});
</script>
<u use:seven={m} {@attach attachment('eight', m)}>{m}</u>
