<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state("bc");
	let b = $state(false);
	let xs = $state([1]);
	const steps = [
		() => { x = 5; b = true; xs = []; },
		() => { x = "a"; b = false; xs = [2]; },
		() => { x = null; b = true; xs = [4,3,2]; },
		() => { x = 5; b = false; xs = [3,2]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}{#if b}<cell k={x}>yes</cell>{/if}</box>
