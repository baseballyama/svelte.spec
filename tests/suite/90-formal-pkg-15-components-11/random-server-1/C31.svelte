<svelte:options runes />

<script>
	import { setContext, unmount } from 'svelte';
	import { called, caught, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C32 from './C32.svelte';
	setContext('w80', 53);
	setContext('w80', 7);
	$effect(() => {
		called('$effect', 100);
		caught(98, () => unmount(C32));
		get(99, 'w80');
	});
	get(101, 'a');
	say(102, vars[1]);
</script>

{vars[0]};t103;
