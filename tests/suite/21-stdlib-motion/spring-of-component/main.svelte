<script>
	import './match-media.js';
	import { Spring } from 'svelte/motion';
	let n = $state(10);
	const motion = Spring.of(() => n, { stiffness: 1, damping: 1 });
</script>

<button onclick={() => (n += 10)}>add</button>
<p>{motion.target} {motion.current}</p>
