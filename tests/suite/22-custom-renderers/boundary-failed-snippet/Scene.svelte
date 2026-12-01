<svelte:options customRenderer="./renderer.js" />
<script>
	let fail = $state(false);
	export function boom() { fail = true; }
	function check(f) { if (f) throw new Error('oops'); return 'fine'; }
</script>
<svelte:boundary>
	<content>{check(fail)}</content>
	{#snippet failed(error, reset)}<failed onclick={() => { fail = false; reset(); }}>{error.message}</failed>{/snippet}
</svelte:boundary>
