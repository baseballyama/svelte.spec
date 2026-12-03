<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(5);
	let b = $state(true);
	let xs = $state([4,5]);
	const steps = [
		() => { x = "a"; b = false; xs = []; },
		() => { x = 5; b = true; xs = []; },
		() => { x = "a"; b = false; xs = []; },
		() => { x = "bc"; b = false; xs = [2,1,3,5]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L"><row data-n={x}>{x}</row></box>
