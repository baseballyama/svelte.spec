<script>
	import './match-media.js';
	import { Spring, Tween } from 'svelte/motion';
	const outerSpring = new Spring(0);
	const outerTween = new Tween(0);
	let mode = $state('none');
	const value = $derived.by(() => {
		if (mode === 'none') return 'none';
		outerSpring.precision = 0.5;
		return 'set';
	});
</script>

<button onclick={() => (mode = 'go')}>go</button>
<p>{value}</p>
