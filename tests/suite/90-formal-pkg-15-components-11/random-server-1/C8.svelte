<svelte:options runes />

<script>
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	say(9, 2);
	$effect(() => {
		called('$effect', 11);
		say(10, p);
	});
	say(12, p + vars[0]);
	say(13, vars[0]);
	export function x() {
		return vars[1];
	}
</script>

{p};{p};{vars[1]};
