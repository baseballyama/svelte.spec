<svelte:options runes />

<script>
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 74);
		say(73, vars[1]);
	});
</script>

{p + vars[1]};{p + vars[0]};{vars[0]};
