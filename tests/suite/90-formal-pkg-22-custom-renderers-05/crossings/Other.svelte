<svelte:options customRenderer="./b.js" />
<script>
	import Back from './Back.svelte';
	let { p, q, children } = $props();
</script>
<ot-A onclickcapture={p} {...q}></ot-A>{@render children?.()}<Back {p} />
