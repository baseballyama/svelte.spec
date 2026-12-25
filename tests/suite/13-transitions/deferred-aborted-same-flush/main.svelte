<script>
	let show = $state(true);
	let inner = $state(true);

	const long = () => ({ duration: 100 });

	function deferred(node) {
		console.log('function');
		return ({ direction }) => {
			console.log('deferred ' + direction);
			return { duration: 100 };
		};
	}
</script>

<button onclick={() => (show = false)}>out</button>
<button onclick={() => { show = true; inner = false; }}>resume and close</button>

{#if show}
	<p out:long>a</p>
	{#if inner}
		<i in:deferred|global>b</i>
	{/if}
{/if}
