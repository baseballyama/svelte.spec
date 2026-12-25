<svelte:options runes customElement={null} />

<script>
	import { getContext, hasContext } from 'svelte';

	console.log('had 0.1#0' + ' ' + hasContext('j'));
	console.log('got 0.1#1' + ' ' + (getContext('k') ?? 'none'));
	console.log('got 0.1#2' + ' ' + (getContext('k') ?? 'none'));
	console.log('init 0.1#3');
</script>


