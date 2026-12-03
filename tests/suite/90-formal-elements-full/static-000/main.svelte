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

<svelte:head><meta name="x" content="y" /></svelte:head>
<Child bind:value={v} />
<div use:act></div>
