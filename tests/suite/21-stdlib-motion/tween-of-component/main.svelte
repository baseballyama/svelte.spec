<script>
	import './match-media.js';
	import { Tween } from 'svelte/motion';
	let n = $state(10);
	const motion = Tween.of(() => n, { duration: 100 });
</script>

<button onclick={() => (n += 10)}>add</button>
<p>{motion.target} {motion.current}</p>
