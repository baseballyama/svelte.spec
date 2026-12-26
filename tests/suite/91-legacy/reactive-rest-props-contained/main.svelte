<script>
	import C from './C.svelte';
	let a = 1;
	let b = 1;
</script>

<C {a} {b} />
<button on:click={() => (a += 1)}>a</button>
<button on:click={() => (b += 1)}>b</button>
