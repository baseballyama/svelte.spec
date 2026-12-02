<script>
	let n = $state(1);
	const get = (v) => Promise.resolve(v);
</script>

<button onclick={() => n++}>more</button>
<div id="a" title={await get(`t${n}`)}><span>{await get(n)}</span></div>
{#each await get([1, 2]) as item}
	<i>{item}</i>
{/each}
