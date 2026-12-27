<svelte:options runes />

<script>
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	get(36, 'b');
	$effect(() => {
		called('$effect', 38);
		get(37, 'w22');
	});
	say(39, 8);
	export function x() {
		return 0;
	}
</script>

{p + vars[0]};{5};
