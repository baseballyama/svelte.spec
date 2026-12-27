<script>
	import Scene from './Scene.svelte';
	const steps = [
		{"v":1,"t":"i"},
		{"v":0,"t":"i"},
		{"v":2,"t":"u"}
	];
	let i = $state(0);
</script>
<section id="out"><Scene {...steps[i]} /></section>
<button id="next" onclick={() => i++}>next</button>
