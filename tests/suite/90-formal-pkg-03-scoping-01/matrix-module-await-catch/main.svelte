<script module>
	const b = 'module';
</script>

{#await Promise.reject('error')}
	<i>pending</i>
{:then b}
	<b>{b}</b>
{:catch b}
	<b>{b}</b>{#if true}<b>{b}</b>{/if}
{/await}
