<script>
	let n = $state(0);
</script>

<button onclick={() => n++}>next</button>
<output>{#if n === 1}<b>one</b>{:else if n > 1}<i>{n}</i>{:else}<u>zero</u>{/if}</output>
<p>{#if await Promise.resolve(n % 2 === 0)}even{:else}odd{/if}</p>
