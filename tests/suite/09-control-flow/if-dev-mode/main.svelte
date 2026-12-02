<script>
	let n = $state(0);
</script>

<button onclick={() => n++}>next</button>
<output>{#if n === 1}<b>one</b>{:else if n === 2}<i>two</i>{:else}<u>{n}</u>{/if}</output>
