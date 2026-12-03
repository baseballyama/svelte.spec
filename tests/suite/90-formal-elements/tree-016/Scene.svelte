<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(null);
	let b = $state(false);
	let xs = $state([5,2,1,3]);
	const steps = [
		() => { x = null; b = false; xs = [5,1,4]; },
		() => { x = 0; b = true; xs = []; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#if b}<cell k={x}>yes</cell>{:else}no{/if}<row data-n={x}>{x}</row></box>
