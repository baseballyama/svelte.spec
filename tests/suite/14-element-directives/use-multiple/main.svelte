<script>
	function a(node, value) {
		console.log('a', value);
		return { destroy: () => console.log('destroy a', value) };
	}
	function b(node) {
		console.log('b');
	}
	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div use:a={1} use:b use:a={2}></div>
{/if}
