<script>
	let p = $state(1);
	let r = $state(3);
	export { p as q, r };
</script>

<button onclick={() => (p = 4)}>assign</button>
<button onclick={() => (r = 5)}>assign</button>
<p>{p}</p>
<p>{r}</p>
