<script>
	let show = $state(true);
	const bind = (name) => {
		let value;
		return {
			get: () => value,
			set: (v) => {
				value = v;
				console.log(name, v === null ? 'null' : 'element');
			}
		};
	};
	const [a, b, c] = ['a', 'b', 'c'].map(bind);
</script>

{#if show}
	<p bind:this={a.get, a.set}></p>
	{#if true}
		<p bind:this={b.get, b.set}></p>
	{/if}
	<p bind:this={c.get, c.set}></p>
{/if}
<button onclick={() => (show = false)}>hide</button>
