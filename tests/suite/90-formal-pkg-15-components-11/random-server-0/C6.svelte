<svelte:options runes />

<script>
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	get(19, 'a');
	$effect(() => {
		called('$effect', 22);
		say(20, vars[0]);
		say(21, p);
	});
</script>

{6};
