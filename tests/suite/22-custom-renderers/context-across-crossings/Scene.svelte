<svelte:options customRenderer="./renderer.js" />
<script>
	import Dom from './Dom.svelte';
	import { getContext, setContext } from 'svelte';
	const k = getContext('k');
	setContext('j', 'from scene');
</script>
<box>{k}<Dom /></box>
