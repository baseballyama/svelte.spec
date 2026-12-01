<script>
	let visible = $state(false);

	function make(name) {
		return () => {
			console.log(name);
			return {};
		};
	}

	const t = { a: { b: make('t.a.b') }, 'my-fn': make('my-fn') };
	const missing = undefined;
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:t.a.b></p>
	<p in:t.my-fn></p>
	<p in:t?.a.b></p>
{/if}
