<svelte:options runes customElement={null} />

<script>
	import { hasContext } from 'svelte';

	console.log('had 0.0#0' + ' ' + hasContext('j'));
	$effect(() => { console.log('run 0.0#1'); });
	console.log('init 0.0#2');
</script>


