<script>
	import Show from './Show.svelte';
	const obj = { a: 1 };
	let count = $state(0);
</script>

<button onclick={() => { obj.a = 2; obj.b = 3; count++; }}>change {count}</button>
<Show {...obj} />
