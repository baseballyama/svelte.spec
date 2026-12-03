<script>
	import './match-media.js';
	import { tweened } from 'svelte/motion';

	const t = tweened(0, { duration: 100 });
</script>

<button on:click={() => t.set(100)}>go</button>
<p>{$t}</p>
