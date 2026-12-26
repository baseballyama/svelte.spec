<script module>
	let shared = 0;
	const inModule = () => shared;
</script>

<script>
	let plain = 0;
	const inScript = () => plain;
</script>

<p>{(plain = 5, plain += 2, console.log(plain++), console.log(++plain), shared = plain + 'm', inScript() + '/' + inModule())}</p>
{#if true}<p title={(plain = 'title', inScript())}></p>{/if}
