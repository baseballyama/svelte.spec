<script>
	let a = $state(0);

	function f(label) {
		if (a) throw new Error(label);
		return label;
	}

	export function fail() {
		a = 1;
	}
</script>

<svelte:boundary onerror={() => { throw new Error('from onerror'); }}>{f('one')}</svelte:boundary>
<svelte:boundary onerror={(e) => console.log(e.message)}>
	{f('two')}
	{#snippet failed(e)}failed {e.message}{/snippet}
</svelte:boundary>
