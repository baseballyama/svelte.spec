<script>
	let show = $state(true);
	function act(label) {
		return (node) => ({ destroy: () => console.log('destroy ' + label, node.isConnected) });
	}
	function att(label) {
		return (node) => () => console.log('cleanup ' + label, node.isConnected);
	}
	const a = act('a');
	const c = act('c');
	const inner = act('inner');
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div use:a {@attach att('b')} use:c>
		<span use:inner {@attach att('inner')}></span>
	</div>
{/if}
