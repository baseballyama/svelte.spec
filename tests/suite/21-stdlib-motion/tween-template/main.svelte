<script>
	import './match-media.js';
	import { Tween } from 'svelte/motion';
	const tween = new Tween(0, { duration: 100 });
</script>

<button onclick={() => (tween.target = 100)}>go</button>
<p>{tween.current} {tween.target}</p>
