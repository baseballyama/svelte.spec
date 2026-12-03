<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(0);
	let b = $state(true);
	let xs = $state([1]);
	const steps = [
		() => { x = 5; b = false; xs = [1,2,5]; },
		() => { x = null; b = false; xs = [2]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#if b}<cell k={x}>yes</cell>{:else}no{/if}{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
