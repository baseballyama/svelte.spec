<script>
	import './match-media.js';
	import { Tween } from 'svelte/motion';
	const outerTween = new Tween(0);
	let mode = $state('none');
	const value = $derived.by(() => {
		if (mode === 'none') return 'none';
		outerTween.target = 1;
		return 'set';
	});
</script>

<button onclick={() => (mode = 'go')}>go</button>
<p>{value}</p>
