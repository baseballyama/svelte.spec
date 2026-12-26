<script>
	let { o } = $props();
</script>

<i>x</i><svelte:boundary><p>a {o.p.q}</p>{#snippet failed(e)}<b>failed</b>{/snippet}</svelte:boundary><u>y</u>
