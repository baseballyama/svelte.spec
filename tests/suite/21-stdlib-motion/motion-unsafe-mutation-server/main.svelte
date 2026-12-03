<script lang="ts">
	import './match-media.js';
	import { Spring, Tween } from 'svelte/motion';
	const spring = new Spring(0);
	const tween = new Tween(0, { duration: 0 });
	const springValue = $derived.by(() => {
		spring.set(1, { instant: true });
		spring.stiffness = 0.5;
		spring.damping = 0.5;
		spring.precision = 0.5;
		return spring.current;
	});
	const tweenValue = $derived.by(() => {
		tween.set(2);
		tween.target = 3;
		return tween.current;
	});
</script>

<p>{springValue} {spring.stiffness} {spring.damping} {spring.precision}</p>
<p>{tweenValue}</p>
