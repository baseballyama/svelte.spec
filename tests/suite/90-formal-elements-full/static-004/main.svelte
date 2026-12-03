<svelte:options customRenderer="./renderer.js" />

<script>
	let v = $state('');
	let el = $state();
	let el2 = $state();
	let items = $state([1, 2]);
	function fn() {
		return {};
	}
	function anim() {
		return {};
	}
	function act() {}
	function att() {}
</script>

{#each items as item (item)}<div animate:anim>{item}</div>{/each}
<div style:color="red"></div>
<div bind:this={el}></div>
{#if v}<p>a</p>{/if}
