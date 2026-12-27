<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(12, 5);
</script>

t13;{p};
