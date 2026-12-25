<svelte:options runes customElement={null} />

<script>
	import { onMount, setContext } from 'svelte';

	onMount(() => { console.log('run 2.0.0#0'); });
	setContext('j', 8);
	console.log('init 2.0.0#2');
	console.log('init 2.0.0#3');
</script>


