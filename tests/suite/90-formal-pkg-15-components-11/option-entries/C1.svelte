<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { all, called, get, say } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	all(1);
	get(2, 'a');
	setContext('b', 'root');
	setContext('d', 'root');
	all(3);
	$effect(() => {
		called('$effect', 5);
		all(4);
	});
	onDestroy(() => {
		called('onDestroy', 7);
		say(6, 1);
	});
</script>

<C2 p={0} /><C4 p={0} />
