<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(2, 1);
</script>

t3;{p};
