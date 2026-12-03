<script>
	import Child from './Child.svelte';
	import Wrapper from './Wrapper.svelte';
	let value = $state();
</script>

<svelte:head>
	<link rel="canonical" href="/test" />
	<meta name="spec-parent" content={String(value)} />
</svelte:head>

<Child bind:value />
<Wrapper />
<Wrapper />
