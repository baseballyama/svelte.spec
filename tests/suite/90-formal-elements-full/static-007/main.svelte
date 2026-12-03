<svelte:options customRenderer="./renderer.js" css="injected" />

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

<div></div>
{#snippet s()}<p>s</p>{/snippet}{@render s()}
<Child bind:value={v} />
