<script>
	let v = $state(null);
	let u = undefined;
</script>

<button onclick={() => (v = 'x')}>set</button>
<button onclick={() => (v = null)}>clear</button>
<input value={v} defaultValue="D" />
<input value={u} defaultValue="D" />
<input defaultValue="D" value={null} />
<progress value={null}></progress>
