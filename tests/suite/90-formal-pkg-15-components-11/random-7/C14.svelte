<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	let { p } = $props();
	setContext('w30', 49);
	setContext('w45', 78);
	get(46, 'w30');
	onMount(() => {
		called('onMount', 49);
		say(47, 7);
		get(48, 'w45');
	});
</script>

t50;t51;{p};
