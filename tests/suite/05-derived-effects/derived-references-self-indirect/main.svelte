<script>
	let n = $state(0);
	let a = $derived(n > 0 ? b : 0);
	let b = $derived(a + 1);
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => console.log(b)}>read</button>
