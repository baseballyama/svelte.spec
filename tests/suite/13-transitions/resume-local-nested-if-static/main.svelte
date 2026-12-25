<script>
	let show = $state(true);
	let on = true;
	let changing = $state(true);

	const long = () => ({ duration: 100 });

	function log(node, name) {
		console.log(name);
		return { duration: 100 };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>
<button onclick={() => (changing = !changing)}>nested</button>

{#if show}
	<p out:long in:log={'direct'}>a</p>
	{#if on}
		<i in:log={'static'}>b</i>
	{/if}
	{#if changing}
		<b in:log={'changing'}>c</b>
	{/if}
{/if}
