<script>
	import './match-media.js';
	import { untrack } from 'svelte';
	import { Spring, Tween } from 'svelte/motion';
	const spring = new Spring(0);
	const tween = new Tween(0);
	let mode = $state('none');
	const value = $derived.by(() => {
		if (mode === 'none') return 'none';
		return untrack(() => {
			spring.set(1, { instant: true });
			tween.set(2, { duration: 0 });
			return `${spring.current} ${tween.current}`;
		});
	});
</script>

<button onclick={() => (mode = 'go')}>go</button>
<p>{value}</p>
