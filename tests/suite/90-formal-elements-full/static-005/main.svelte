<svelte:options customRenderer="./renderer.js" />

<script>
	import Child from './Child.svelte';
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

<svelte:element this={'div'}></svelte:element>
<Child bind:value={v} />
<div class:on={true}></div>
{#each items as item}{@const d = item * 2}<p>{d}</p>{/each}
<div className="x"></div>
<a href="/"><a href="/">x</a></a>
<textarea value="v">c</textarea>
