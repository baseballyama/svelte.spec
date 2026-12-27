<script>
	import Scene from './Scene.svelte';
	const steps = [
		{"v":1,"xs":["p","q"]},
		{"v":0,"xs":["q","r","p"]}
	];
	let i = $state(0);
</script>
<section id="out"><Scene {...steps[i]} /></section>
<button id="next" onclick={() => i++}>next</button>
