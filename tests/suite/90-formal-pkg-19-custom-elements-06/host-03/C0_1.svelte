<svelte:options runes customElement={null} />

<script>
	import { getContext, setContext } from 'svelte';

	console.log('init 0.1#0');
	setContext('k', 6);
	console.log('got 0.1#2' + ' ' + (getContext('k') ?? 'none'));
</script>


