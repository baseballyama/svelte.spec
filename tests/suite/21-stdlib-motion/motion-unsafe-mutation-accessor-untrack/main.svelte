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
			spring.stiffness = 0.5;
			spring.damping = 0.25;
			spring.precision = 0.125;
			spring.target = 3;
			tween.target = 4;
			return [spring.stiffness, spring.damping, spring.precision, spring.target, tween.target].join(' ');
		});
	});
</script>

<button onclick={() => (mode = 'go')}>go</button>
<p>{value}</p>
