<script>
	import A from './A.svelte';
	import B from './B.svelte';

	// the head before hydration (in hydrate mode, the server's head content)
	export const pre = typeof document === 'undefined' ? [] : [...document.head.querySelectorAll('meta[name]')];
</script>

<A />
<B />
<svelte:head><meta name="main" /></svelte:head>
