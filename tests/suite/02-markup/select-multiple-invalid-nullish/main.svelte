<script>
	let v = $state(['b']);
</script>

<button onclick={() => (v = null)}>n</button>
<button onclick={() => (v = undefined)}>u</button>
<select multiple value={null}><option selected>a</option><option>b</option></select>
<select multiple value={undefined}><option selected>a</option><option>b</option></select>
<select multiple value={v}><option>a</option><option>b</option></select>
