<script>
	import Scene from './Scene.svelte';
	let color = $state('red');
</script>
<div><Scene --color={color} /></div>
<button onclick={() => (color = 'blue')}>x</button>
