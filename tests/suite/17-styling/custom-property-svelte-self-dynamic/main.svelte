<script>
	import Slider from './Slider.svelte';
	let outer = $state('black');
	let nested = $state('red');
</script>

<button onclick={() => { outer = 'yellow'; nested = 'lime'; }}>update</button>
<Slider id="s" --rail={outer} {nested} />
