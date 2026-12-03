<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(5);
	let b = $state(false);
	let xs = $state([1,2]);
	const steps = [
		() => { x = "bc"; b = false; xs = [1,2,3]; },
		() => { x = "bc"; b = true; xs = []; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L"><row data-n={x}>{x}</row>{#if b}<cell k={x}>yes</cell>{:else}no{/if}</box>
