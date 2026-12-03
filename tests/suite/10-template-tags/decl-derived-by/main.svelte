<script>
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
{let d = $derived.by(() => n * 2)}
{const t = $state.raw({ v: 'raw' })}
<p>{d} {t.v}</p>
