<script>
	const t = (node, duration) => ({ duration });
	let items = $state.raw([1, 2, 3]);
</script>

<button onclick={() => (items = [3])}>first</button>
<button onclick={() => (items = [1])}>second</button>
<div>{#each items as k (k)}<p data-key={k} out:t={k === 2 ? 50 : 100}></p>{/each}</div>
