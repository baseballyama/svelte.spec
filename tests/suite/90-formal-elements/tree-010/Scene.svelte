<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(0);
	let b = $state(false);
	let xs = $state([3,4,2]);
	const steps = [
		() => { x = null; b = true; xs = [4,1,3]; },
		() => { x = null; b = true; xs = [3]; },
		() => { x = "bc"; b = true; xs = [5]; },
		() => { x = "a"; b = true; xs = []; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L"><row data-n={x}>{x}</row><row data-n={x}>{x}</row><row data-n={x}>{x}</row></box>
