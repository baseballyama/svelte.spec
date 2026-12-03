<script>
	let v = $state(undefined);
	let n = $state(null);
</script>

<button onclick={() => (v = 'a')}>a</button>
<button onclick={() => (v = undefined)}>u</button>
<select value={v}><option>a</option><option selected>b</option></select>
<select value={null}><option>a</option><option selected>b</option></select>
<select value={n}><option>a</option><option selected>b</option></select>
