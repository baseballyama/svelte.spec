<script>
	import Scene from './Scene.svelte';
	const steps = [
		{"v":1,"t":"a","xs":["p","q"]},
		{"v":0,"t":"b","xs":["q","r","p"]},
		{"v":0,"t":"b","xs":[]},
		{"v":null,"t":null,"xs":["p"]}
	];
	let i = $state(0);
</script>
<section id="out"><Scene {...steps[i]} /></section>
<button id="next" onclick={() => i++}>next</button>
