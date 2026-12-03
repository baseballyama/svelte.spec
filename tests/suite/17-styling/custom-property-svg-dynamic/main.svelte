<script>
	import Shape from './Shape.svelte';
	let rect = $state('green');
	/** @type {string | null} */
	let circle = $state('red');
</script>

<button onclick={() => { rect = 'yellow'; circle = null; }}>a</button>
<button onclick={() => (circle = 'blue')}>b</button>
<svg><Shape --rect-color={rect} --circle-color={circle} /></svg>
