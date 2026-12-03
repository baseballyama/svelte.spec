<script>
	let n = $state(0);
	let show = $state(true);
	let thrown = false;
	function throwingUpdate(node, value) {
		return {
			update(value) {
				console.log('update', value);
				throw new RangeError('update');
			}
		};
	}
	function throwingDestroy(node) {
		return {
			destroy() {
				console.log('destroy');
				throw new EvalError('destroy');
			}
		};
	}
	function onerror(error) {
		console.log(error.constructor.name);
	}
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
<svelte:boundary {onerror}>
	<div use:throwingUpdate={n}></div>
	{#snippet failed()}<p>update failed</p>{/snippet}
</svelte:boundary>
<svelte:boundary {onerror}>
	<div
		{@attach (node) => {
			console.log('attach', n);
			return () => {
				console.log('cleanup');
				if (!thrown) {
					thrown = true;
					throw new SyntaxError('cleanup');
				}
			};
		}}
	></div>
	{#snippet failed()}<p>cleanup failed</p>{/snippet}
</svelte:boundary>
<svelte:boundary {onerror}>
	{#if show}<div use:throwingDestroy></div>{/if}
	<span></span>
	{#snippet failed()}<p>destroy failed</p>{/snippet}
</svelte:boundary>
