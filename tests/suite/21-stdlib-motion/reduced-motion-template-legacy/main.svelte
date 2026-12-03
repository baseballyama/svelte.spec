<script>
	import './match-media.js';
	import { prefersReducedMotion } from 'svelte/motion';
</script>

<p>{prefersReducedMotion.current}</p>
