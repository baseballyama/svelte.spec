<script>
	let tag = $state('div');
	let active = $state(true);
	let el = $state();
	function action(node) {
		console.log('action ' + node.localName);
	}
	function attachment(node) {
		console.log('attach ' + node.localName);
	}
</script>

<svelte:element
	this={tag}
	bind:this={el}
	class="a"
	class:active
	style:color="red"
	onclick={() => console.log('click')}
	use:action
	{@attach attachment}
></svelte:element>
<button onclick={() => (active = false)}>off</button>
<output>{el?.localName}</output>
