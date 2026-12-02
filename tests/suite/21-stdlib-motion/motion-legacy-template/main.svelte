<script>
	import './match-media.js';
	import { Spring, Tween } from 'svelte/motion';
	const spring = new Spring(0, { stiffness: 1, damping: 1 });
	const tween = new Tween(0, { duration: 100 });
</script>

<button on:click={() => { spring.target = 10; tween.target = 10; }}>go</button>
<p>{spring.current} {tween.current}</p>
