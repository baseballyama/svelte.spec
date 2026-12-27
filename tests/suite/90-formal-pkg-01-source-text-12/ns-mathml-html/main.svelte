<script>
	import Scene from './Scene.svelte';
	const steps = [
		{"v":1,"t":"mi"}
	];
	let i = $state(0);
</script>
<math id="out"><Scene {...steps[i]} /></math>
<button id="next" onclick={() => i++}>next</button>
