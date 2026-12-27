<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(19, 8);
</script>

t20;{p};
