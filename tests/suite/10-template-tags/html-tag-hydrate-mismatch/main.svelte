<script>
	let n = $state(0);
</script>

<button onclick={() => n++}>inc</button>
<div>{@html $effect.tracking() ? '<b>client ' + n + '</b>' : '<i>server</i>'}</div>
