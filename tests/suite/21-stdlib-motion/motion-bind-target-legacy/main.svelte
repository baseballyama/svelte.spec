<script>
	import './match-media.js';
	import { Spring, Tween } from 'svelte/motion';
	const spring = new Spring(0);
	const tween = new Tween(0, { duration: 100 });
</script>

<input type="number" bind:value={spring.target} />
<input type="number" bind:value={tween.target} />
<p>{spring.current} {tween.current}</p>
