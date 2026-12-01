<script>
	let f = () => {};
</script>

<svelte:head>
	<title>{await Promise.resolve('t')}</title>
	<meta name="x" content={await Promise.resolve('c')} />
</svelte:head>

<svelte:window onresize={await Promise.resolve(f)} />
<svelte:document onclick={await Promise.resolve(f)} />
<svelte:body onclick={await Promise.resolve(f)} />

<svelte:boundary onerror={await Promise.resolve(f)}>
	<p>x</p>
</svelte:boundary>
