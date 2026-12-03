<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(null);
	let b = $state(false);
	let xs = $state([2,3,4]);
	const steps = [
		() => { x = "a"; b = true; xs = []; },
		() => { x = 5; b = false; xs = []; },
		() => { x = 0; b = false; xs = []; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L"><row data-n={x}>{x}</row></box>
