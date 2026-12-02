<script>
	let list = $state([]);
	let [x = 'dx', , z = 'dz'] = $derived(list);
</script>

<button onclick={() => (list = [1, 2, 3])}>fill</button>
<button onclick={() => (list = [undefined, 2, null])}>holes</button>
<output>{x} {z} {String(z)}</output>
