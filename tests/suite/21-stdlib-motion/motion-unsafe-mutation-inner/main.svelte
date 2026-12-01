<script>
	import './match-media.js';
	import { Spring, Tween } from 'svelte/motion';
	const outerSpring = new Spring(0);
	const outerTween = new Tween(0);
	let mode = $state('none');
	const value = $derived.by(() => {
		if (mode === 'none') return 'none';
		const s = new Spring(0);
		s.set(1, { instant: true });
		const tw = new Tween(0);
		tw.set(2, { duration: 0 });
		return s.current + ' ' + tw.current;
	});
</script>

<button onclick={() => (mode = 'go')}>go</button>
<p>{value}</p>
