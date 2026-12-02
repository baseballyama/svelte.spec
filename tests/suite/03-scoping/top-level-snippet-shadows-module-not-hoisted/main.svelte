<script module>
	let s = 'module';
</script>

<script>
	let n = $state(1);
	function later() {
		return typeof s;
	}
</script>

{#snippet s()}
	<p>snippet {n}</p>
{/snippet}

{@render s()}
<b>{later()}</b>
<u>{typeof s}</u>
<button onclick={() => n++}>inc</button>
