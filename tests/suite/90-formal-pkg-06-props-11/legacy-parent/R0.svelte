<svelte:options customElement={{ tag: 'ce-f-p0611-legacy-parent-0' }} />

<script>
	import A from './A.svelte';
	import B from './B.svelte';

	export let a = undefined;
</script>

<A {...$$props} />
<B {...$$restProps} />
