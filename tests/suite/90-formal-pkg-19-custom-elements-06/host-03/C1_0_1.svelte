<svelte:options runes customElement={null} />

<script>
	import { getContext, setContext } from 'svelte';

	setContext('j', 3);
	console.log('got 1.0.1#1' + ' ' + (getContext('k') ?? 'none'));
	$effect.pre(() => console.log('init 1.0.1#2'));
</script>


