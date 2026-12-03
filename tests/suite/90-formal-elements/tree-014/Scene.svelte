<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(5);
	let b = $state(true);
	let xs = $state([1,2,4,3]);
	const steps = [
		() => { x = "bc"; b = false; xs = [1,3,5,4]; },
		() => { x = 0; b = true; xs = [5,3]; },
		() => { x = "bc"; b = false; xs = [1,3,5,2]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#if b}<cell k={x}>yes</cell>{:else}no{/if}{x}<row data-n={x}>{x}</row></box>
