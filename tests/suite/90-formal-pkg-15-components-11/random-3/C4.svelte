<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f5 as F5 } from './functions.svelte.js';
	import C8 from './C8.svelte';
	let { p } = $props();
	say(10, vars[0]);
	get(11, 'b');
	onMount(() => {
		called('onMount', 13);
		say(12, p);
	});
	get(14, 'a');
</script>

t15;<div><F5 p={4} /></div><C8 p={p} />
