<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, refs } from './run.js';
	import { f11 as F11, f2 as F2 } from './functions.svelte.js';
	setContext('b', 45);
	setContext('b', 41);
	get(1, 'a');
	onDestroy(() => {
		called('onDestroy', 3);
		get(2, 'b');
	});
	get(4, 'a');
</script>

<F2 p={5} bind:this={refs[32]} />t33;<div><F11 p={4} /></div>
