<script>
	import './window-globals.js';
	let y = $state(0);
	let x = $state(0);
</script>

<svelte:window bind:scrollY={y} bind:scrollX={x} />
<output>{x} {y}</output>
