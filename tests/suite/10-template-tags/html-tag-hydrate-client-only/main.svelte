<script>
	let n = $state(0);
</script>

<button onclick={() => n++}>inc</button>
<p>a{@html $effect.tracking() ? '<b>client ' + n + '</b>' : null}z</p>
