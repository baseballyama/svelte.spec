<script>
	let visible = $state(false);

	/** @param {string} name */
	function make(name) {
		return () => {
			console.log(name);
			return {};
		};
	}

	const fadé = make('fadé');
	const t = make('t');
	t.ünï = make('t.ünï');
	t['a-b'] = { c: make('t.a-b.c') };
	t.$_9 = make('t.$_9');
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:fadé></p>
	<p in:t.ünï></p>
	<p in:t.a-b.c></p>
	<p in:t.$_9></p>
	<p in:t.></p>
	<p in:t..ünï></p>
{/if}
