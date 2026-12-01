<svelte:options customRenderer="./renderer.js" />
<script>
	import Dom from './Dom.svelte';
	let fail = $state(false);
	let tag = $state('x-el');
	export function boom() { fail = true; }
	function check(f) { if (f) throw new Error('oops'); return 'fine'; }
</script>
{#snippet own(name, n)}<own>{name} {n}</own>{/snippet}
{#snippet item(name, n)}<item>{name} {n}</item>{/snippet}
<box>{@render own('b', 2)}</box>
<Dom {item}><kid>child</kid></Dom>
<svelte:element this={tag}>el</svelte:element>
<svelte:boundary>
	<content>{check(fail)}</content>
	{#snippet failed(error)}<failed>{error.message}</failed>{/snippet}
</svelte:boundary>
