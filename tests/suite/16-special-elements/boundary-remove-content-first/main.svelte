<script>
	let n = $state(0);
	function check(v) {
		if (v > 0) throw new Error('fail');
		return v;
	}
	function onerror() {
		console.log('onerror, content present: ' + (document.querySelector('#content') !== null));
	}
</script>

<svelte:boundary {onerror}>
	<p id="content">{check(n)}</p>
	{#if true}
		{(() => {
			$effect(() => () => console.log('teardown'));
		})()}
	{/if}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
