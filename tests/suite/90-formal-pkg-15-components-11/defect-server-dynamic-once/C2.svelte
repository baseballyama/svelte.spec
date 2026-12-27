<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(1, 1);
</script>

t2;{p};
