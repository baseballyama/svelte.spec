<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(14, 6);
</script>

t15;{p};
