<script>
	import A from './A.svelte';
	import B from './B.svelte';

	const main = Promise.withResolvers();
	const a = Promise.withResolvers();
	const b = Promise.withResolvers();

	setTimeout(() => {
		main.resolve(true);
		setTimeout(() => {
			b.resolve(true);
			setTimeout(() => a.resolve(true));
		});
	});
</script>

<svelte:head>
	{#if await main.promise}
		<title>Main</title>
	{/if}
</svelte:head>

<A promise={a.promise} />
<B promise={b.promise} />
