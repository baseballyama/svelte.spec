<svelte:options runes customElement={null} />

<script>
	import { hasContext } from 'svelte';

	console.log('had 2.0.0#0' + ' ' + hasContext('j'));
	$effect(() => { console.log('run 2.0.0#1'); });
</script>


