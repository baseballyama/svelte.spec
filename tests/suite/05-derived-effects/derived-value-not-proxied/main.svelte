<script>
	let n = $state(1);
	let obj = $derived({ count: n });
</script>

<button onclick={() => obj.count++}>mutate</button>
<button onclick={() => n++}>inc</button>
<output>{obj.count}</output>
