<svelte:options runes={false} customRenderer="./embed.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	export let m = 'd';
	const seven = action('seven');
	onMount(() => {
		log('child mount');
		return () => log('child unmount');
	});
</script>
<u use:seven={m} {@attach attachment('eight', m)}>{m}</u>
