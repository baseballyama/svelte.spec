<svelte:options css="injected" />

<script>
	import { hydratable } from 'svelte';
	const value = await hydratable('greeting', () => Promise.resolve('hello'));
</script>

<svelte:head>
	<title>Title</title>
	<meta name="description" content={value} />
</svelte:head>

<p>{value}</p>

<style>
	p {
		color: red;
	}
</style>
