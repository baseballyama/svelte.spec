<script>
	import './window-globals.js';
	let y = $state(50);
	let x = $state(60);
	$effect(() => {
		const original = globalThis.scrollTo;
		globalThis.scrollTo = (a, b) => console.log('scrollTo ' + a + ' ' + b);
		return () => (globalThis.scrollTo = original);
	});
</script>

<svelte:window bind:scrollY={y} bind:scrollX={x} />
<output>{x} {y}</output>
