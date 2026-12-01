<script>
	import './window-globals.js';
	// $effect.pre in the instance script runs when it is created, before the template
	// (and so the bindings) are created: the spy is in place before the bindings run.
	$effect.pre(() => {
		const original = globalThis.scrollTo;
		globalThis.scrollTo = (a, b) => console.log('scrollTo ' + a + ' ' + b);
		return () => (globalThis.scrollTo = original);
	});
	let y = $state(50);
	let x = $state(60);
</script>

<svelte:window bind:scrollY={y} bind:scrollX={x} />
<output>{x} {y}</output>
