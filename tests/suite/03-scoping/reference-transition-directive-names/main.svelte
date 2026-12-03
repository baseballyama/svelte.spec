<script>
	let show = $state(false);

	/** @param {string} label */
	function make(label) {
		return () => {
			console.log(label);
			return { duration: 0 };
		};
	}

	const t = make('outer t');
	const i = make('outer i');
	const o = make('outer o');
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#each [{ t: make('inner t'), i: make('inner i'), o: make('inner o') }] as { t, i, o }}
	{#if show}
		<p transition:t>a</p>
		<p in:i out:o>b</p>
	{/if}
{/each}
