<script>
	let v = $state(true);
</script>

<button onclick={() => (v = !v)}>go</button>
<input DISABLED={v} Required={v} />
<select MULTIPLE={v}><option>a</option></select>
<details OPEN={v}></details>
<form NOVALIDATE={v}></form>
