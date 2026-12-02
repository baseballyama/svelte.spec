<script>
	let k = $state(0);
	function act(node, value) {
		console.log('called', value);
		return {
			update: (v) => console.log('update', v),
			destroy: () => console.log('destroy', value)
		};
	}
</script>

<button onclick={() => k++}>next</button>
{#key k}
	<div use:act={k}></div>
{/key}
