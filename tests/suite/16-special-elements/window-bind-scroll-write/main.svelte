<script>
	import './window-globals.js';
	import { spy_scroll } from './scroll-spy.js';
	let y = $state(0);
	let x = $state(0);
	$effect(() => {
		return spy_scroll();
	});
</script>

<svelte:window bind:scrollY={y} bind:scrollX={x} />
<button onclick={() => (y = 200)}>y</button>
<button onclick={() => (x = 30)}>x</button>
<button onclick={() => (y = null)}>null</button>
