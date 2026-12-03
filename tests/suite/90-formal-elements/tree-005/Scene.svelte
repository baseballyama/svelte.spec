<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state("bc");
	let b = $state(false);
	let xs = $state([3,1]);
	const steps = [
		() => { x = "a"; b = false; xs = []; },
		() => { x = null; b = false; xs = [4,1,2]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{x}{x}{#if b}<cell k={x}>yes</cell>{/if}</box>
