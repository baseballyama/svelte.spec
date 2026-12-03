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

<svelte:element this={'div'}></svelte:element>
<svelte:element this={'div'} bind:this={el2}></svelte:element>
