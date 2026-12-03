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

<svelte:boundary><p>x</p></svelte:boundary>
<Child bind:value={v} />
<div style:color="red"></div>
<div {@attach att}></div>
<div />
<div className="x"></div>
<img src="x.png" />
