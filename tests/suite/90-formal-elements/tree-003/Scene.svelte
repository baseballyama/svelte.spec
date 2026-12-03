<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(null);
	let b = $state(false);
	let xs = $state([2,5,3]);
	const steps = [
		() => { x = 0; b = false; xs = [4]; },
		() => { x = "bc"; b = false; xs = [3]; },
		() => { x = "a"; b = true; xs = [4]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#if b}<cell k={x}>yes</cell>{/if}{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
