<script>
	let open = $state(false);
	let count = $state(0);
</script>

<details {open} title={count}><summary>s</summary></details>
<button onclick={() => (count += 1)}>count</button>
<button onclick={() => (open = !open)}>toggle</button>
