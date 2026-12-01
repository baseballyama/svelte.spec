<script>
	import Show from './Show.svelte';
	let count = $state(0);
	let obj = $state({ n: 0 });
</script>

<button onclick={() => { count++; obj.n++; }}>inc</button>
<Show value={count} />
<Show value={count * 10} />
<Show value="{count}!" />
<Show value={obj.n} />
