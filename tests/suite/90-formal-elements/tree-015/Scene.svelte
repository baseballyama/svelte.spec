<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(0);
	let b = $state(false);
	let xs = $state([5,2,4,1]);
	const steps = [
		() => { x = 5; b = false; xs = [2]; },
		() => { x = 0; b = true; xs = [5,3,1]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">u-v</box>
