<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state("bc");
	let b = $state(false);
	let xs = $state([2]);
	const steps = [
		() => { x = 5; b = true; xs = [2,5]; },
		() => { x = 5; b = false; xs = []; },
		() => { x = "bc"; b = false; xs = []; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#if b}<cell k={x}>yes</cell>{/if}</box>
