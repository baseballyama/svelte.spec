<script>
	import Scene from './Scene.svelte';
	const steps = [
		{"v":1,"t":"a"},
		{"v":2,"t":"b"}
	];
	let i = $state(0);
</script>
<section id="out"><Scene {...steps[i]} /></section>
<button id="next" onclick={() => i++}>next</button>
