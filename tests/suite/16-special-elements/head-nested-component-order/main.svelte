<script>
	import HeadNested from './HeadNested.svelte';
	import Nested from './Nested.svelte';
</script>

<svelte:head>
	{#if true}
		{@html '<meta name="spec-main-html">'}
		<meta name="spec-main" />
		<HeadNested />
	{/if}
</svelte:head>

<Nested />
