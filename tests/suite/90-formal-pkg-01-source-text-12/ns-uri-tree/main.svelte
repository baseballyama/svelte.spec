<script>
	import Scene from './Scene.svelte';
	const steps = [
		{"v":1,"t":"a","xs":["a","title"]},
		{"v":0,"t":"a","xs":["g"]},
		{"v":2,"t":"q","xs":[]}
	];
	let i = $state(0);
</script>
<svg id="out"><Scene {...steps[i]} /></svg>
<button id="next" onclick={() => i++}>next</button>
