<script>
	import './match-media.js';
	import { Spring } from 'svelte/motion';
	export const spring = new Spring(0);
</script>

<button onclick={() => spring.set(10)}>go</button>
<p>{spring.current}</p>
