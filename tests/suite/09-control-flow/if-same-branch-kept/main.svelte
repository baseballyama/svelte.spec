<script>
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
<output>{#if n}<span>{n}</span>{:else}<b>none</b>{/if}</output>
