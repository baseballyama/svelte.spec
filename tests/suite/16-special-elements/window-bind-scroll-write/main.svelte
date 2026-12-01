<script>
	import './window-globals.js';
	let y = $state(0);
	let x = $state(0);
	$effect(() => {
		const original = globalThis.scrollTo;
		globalThis.scrollTo = (a, b) => console.log('scrollTo ' + a + ' ' + b);
		return () => (globalThis.scrollTo = original);
	});
</script>

<svelte:window bind:scrollY={y} bind:scrollX={x} />
<button onclick={() => (y = 200)}>y</button>
<button onclick={() => (x = 30)}>x</button>
<button onclick={() => (y = null)}>null</button>
