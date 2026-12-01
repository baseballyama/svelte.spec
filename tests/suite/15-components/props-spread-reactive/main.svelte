<script>
	import Show from './Show.svelte';
	let obj = $state({ a: 1 });
</script>

<button onclick={() => { obj.b = 2; delete obj.a; }}>change</button>
<button onclick={() => (obj = { z: 26 })}>replace</button>
<Show {...obj} />
