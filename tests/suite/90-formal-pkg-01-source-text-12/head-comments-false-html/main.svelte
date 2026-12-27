<script>
	import Scene from './Scene.svelte';
	const steps = [
		{"v":1},
		{"v":0},
		{"v":2}
	];
	let i = $state(0);
</script>
<section id="out"><Scene {...steps[i]} /></section>
<button id="next" onclick={() => i++}>next</button>
