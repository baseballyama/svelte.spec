<script>
	let n = $state(0);
</script>

<button onclick={() => n++}>inc</button>
<p>a{@html $effect.tracking() ? (n ? '<b>client</b>' : null) : '<i>server</i>'}z</p>
